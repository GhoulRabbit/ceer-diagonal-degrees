import Columns


/-! The four-by-two example from the paragraph preceding the extension
lemma. The first alphabet consists of pairs of bits. Its first bit is
the class of the digit under integer division by 2. -/
namespace Bushy.Example
open System

inductive Stem (γ : Type) where
  | start
  | tip (x : γ)
  deriving DecidableEq

open Stem
instance {γ : Type} : Preorder (Stem γ) where
  le x y := x = start ∨ x = y
  le_refl x := Or.inr rfl
  le_trans _ _ _ h g := h.elim Or.inl (fun e => e.symm ▸ g)

theorem tip_eq {γ : Type} {x : γ} {t : Stem γ} (h : tip x ≤ t) : t = tip x := by
  rcases (show (tip x : Stem γ) = start ∨ tip x = t from h) with a|a
  · cases a
  · exact a.symm

theorem start_lt {γ : Type} (t : γ) : (start : Stem γ) < tip t := by
  exact ⟨Or.inl rfl, fun h => by cases tip_eq h⟩

def col {α : Type} [Preorder α] (S : System α) (γ : Type) :
    Column S (Stem γ) where
  cert _ _ := True
  persist := by intros; trivial
  edge _ _ := True
  k := 2
  positive := by decide

abbrev fan {γ : Type} (P : Stem γ → Prop) (x : Stem γ) :=
  Tree (fun _ => True) (fun _ _ => True) 2 P x

theorem tip_hit {γ : Type} {P : Stem γ → Prop} {i : γ}
    (h : fan P (tip i)) : P (tip i) := by
  cases h with
  | leaf _ hit => exact hit
  | node _ s many moves _ =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) many)
    have hlt := (moves y hy).1
    exact (hlt.ne (tip_eq hlt.le).symm).elim

theorem no_split {γ : Type} {P : Stem γ → Prop} (h0 : ¬ P start)
    (unique : ∀ x y, P x → P y → x = y) : ¬ fan P start := by
  intro h
  cases h with
  | leaf _ hit => exact h0 hit
  | node _ s many moves kids =>
    have all : ∀ v ∈ s, P v := by
      intro v hv
      cases v with
      | start => exact (lt_irrefl _ (moves start hv).1).elim
      | tip i => exact tip_hit (kids _ hv)
    have little : s.card ≤ 1 := Finset.card_le_one.mpr
      (fun x hx y hy => unique x y (all _ hx) (all _ hy))
    omega

theorem two {γ : Type} [DecidableEq γ] {P : Stem γ → Prop} (a b : γ)
    (hne : a ≠ b) (ha : P (tip a)) (hb : P (tip b)) : fan P start := by
  refine Tree.node trivial {tip a,tip b} ?_ ?_ ?_
  · simp [hne]
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> exact ⟨start_lt _,trivial⟩
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact Tree.leaf trivial ha
    · exact Tree.leaf trivial hb

abbrev First := Unit × Stem (Bool × Bool)
abbrev Both := First × Stem Bool
def F := append (col System.empty (Bool × Bool))
def S := append (col F Bool)
def root : Both := (((), start), start)
def bad (z : Both) : Prop :=
  ∃ b i : Bool, z.1.2 = tip (b,i) ∧ z.2 = tip b
def leaves (z : Both) : Prop :=
  z.1.2 = start ∧ ∃ b : Bool, z.2 = tip b

theorem upward : S.Up bad := by
  rintro x y h _ _ ⟨b,i,hu,hv⟩
  have hu' : x.1.2 ≤ y.1.2 := h.1.2
  have hv' : x.2 ≤ y.2 := h.2
  rw [hu] at hu'
  rw [hv] at hv'
  exact ⟨b,i,tip_eq hu',tip_eq hv'⟩

theorem second_small (x : Stem (Bool × Bool)) :
    ¬ fan (fun y => bad (((),x),y)) start := by
  apply no_split
  · rintro ⟨_,_,_,h⟩; cases h
  · rintro y z ⟨b,i,h,hb⟩ ⟨c,j,h',hc⟩
    change x = tip (b,i) at h
    change x = tip (c,j) at h'
    have he := h.symm.trans h'
    simp only [Stem.tip.injEq,Prod.mk.injEq] at he
    exact hb.trans ((congrArg tip he.1).trans hc.symm)

theorem root_small : ¬ S.big root bad := by
  intro h
  have tree : fan (fun x => fan (fun y => bad (((),x),y)) start) start := h.2.2
  exact no_split (P := fun x => fan (fun y => bad (((),x),y)) start) (second_small start) (fun x _ hx _ => (second_small x hx).elim) tree

theorem displayed : S.big root leaves := by
  refine ⟨⟨⟨trivial,trivial⟩,trivial⟩,⟨⟨trivial,trivial⟩,Tree.leaf trivial ?_⟩⟩
  exact two false true (by decide) ⟨rfl,false,rfl⟩ ⟨rfl,true,rfl⟩

theorem all_leaves_big {z : Both} (hz : leaves z) : S.big z bad := by
  rcases z with ⟨⟨⟨⟩,x⟩,y⟩
  rcases hz with ⟨hx,b,hy⟩
  change x = start at hx
  change y = tip b at hy
  subst x
  subst y
  refine ⟨⟨⟨trivial,trivial⟩,trivial⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
  exact two (b,false) (b,true) (by simp)
    (Tree.leaf trivial ⟨b,false,rfl,rfl⟩) (Tree.leaf trivial ⟨b,true,rfl,rfl⟩)

/-- All assumptions of the extension theorem hold. Because every
displayed leaf is big, a successful extension is necessarily strict. -/
theorem strict_needed :
    ∃ u v, leaves u ∧ u < v ∧ S.ok v ∧ ¬ S.big v bad := by
  have hs : S.Stable := (empty_stable.append_column _).append_column _
  obtain ⟨u,_,_,hu,v,uv,ov,hv⟩ := hs.extension upward displayed root_small
  refine ⟨u,v,hu,⟨uv,?_⟩,ov,hv⟩
  intro vu
  have eqStem {γ : Type} {a b : Stem γ} (ab : a ≤ b) (ba : b ≤ a) : a = b := by
    rcases (show a = start ∨ a = b from ab) with h|h
    · rcases (show b = start ∨ b = a from ba) with g|g
      · exact h.trans g.symm
      · exact g.symm
    · exact h
  have eq : u = v :=
    Prod.ext (Prod.ext (Subsingleton.elim _ _) (eqStem uv.1.2 vu.1.2)) (eqStem uv.2 vu.2)
  exact hv (eq ▸ all_leaves_big hu)

end Bushy.Example
