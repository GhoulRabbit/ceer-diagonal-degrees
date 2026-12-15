import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Basic

/-!
A finite tree is described by an inductive proof. Its allowed branching
sets can encode any fixed successor relation and any positive lower
bound. Subject to legality, a witness may stop at the root.
-/
namespace Bushy

universe u v
variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

/-- Only legal nodes may occur. The successor relation can be more
restrictive than strict extension. The order condition is explicit. -/
inductive Tree (legal : β → Prop) (edge : β → β → Prop)
    (k : ℕ) (P : β → Prop) : β → Prop where
  | leaf {b : β} (ok : legal b) (hit : P b) : Tree legal edge k P b
  | node {b : β} (ok : legal b) (s : Finset β) (many : k ≤ s.card)
      (moves : ∀ v ∈ s, b < v ∧ edge b v)
      (kids : ∀ v ∈ s, Tree legal edge k P v) : Tree legal edge k P b

theorem Tree.root {L : β → Prop} {R : β → β → Prop} {k : ℕ}
    {P : β → Prop} {b : β} (h : Tree L R k P b) : L b := by
  cases h with
  | leaf ok _ => exact ok
  | node ok _ _ _ _ => exact ok

theorem Tree.map {L M P Q : β → Prop} {R : β → β → Prop} {k : ℕ}
    {b : β} (h : Tree L R k P b)
    (legal : ∀ v, L v → M v)
    (keep : ∀ v, b ≤ v → L v → P v → Q v) : Tree M R k Q b := by
  induction h with
  | @leaf b ok hit => exact .leaf (legal b ok) (keep b le_rfl ok hit)
  | @node b ok s many moves kids ih =>
    refine .node (legal b ok) s many moves ?_
    intro v hv
    exact ih v hv (fun w hle => keep w (le_trans (moves v hv).1.le hle))

/-- In one column, grafting alone suffices at the leaves. -/
theorem Tree.graft {L P Q : β → Prop} {R : β → β → Prop} {k : ℕ}
    {b : β} (h : Tree L R k P b)
    (grow : ∀ v, b ≤ v → L v → P v → Tree L R k Q v) :
    Tree L R k Q b := by
  induction h with
  | @leaf b ok hit => exact grow b le_rfl ok hit
  | @node b ok s many moves kids ih =>
    refine .node ok s many moves ?_
    intro v hv
    exact ih v hv (fun w hle => grow w (le_trans (moves v hv).1.le hle))

/-- The first coordinates. 'big a P' means a witness rooted at a, all
of whose leaves meet P. No extension principle is part of this record. -/
structure System (α : Type u) [Preorder α] where
  ok : α → Prop
  big : α → (α → Prop) → Prop
  root : ∀ {a P}, big a P → ok a
  atRoot : ∀ {a} {P : α → Prop}, ok a → P a → big a P
  map : ∀ {a P Q}, big a P → (∀ u, a ≤ u → ok u → P u → Q u) → big a Q

namespace System

def Up (S : System α) (P : α → Prop) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → S.ok x → S.ok y → P x → P y

def Dense (S : System α) (a : α) (P : α → Prop) : Prop :=
  ∀ x, a ≤ x → S.ok x → S.big x P

/-- Contrapositive of the further-extension assertion. -/
def Stable (S : System α) : Prop :=
  ∀ ⦃a A B⦄, S.Up B → S.big a A →
    (∀ u, a ≤ u → S.ok u → A u → S.Dense u B) → S.big a B

variable {S : System α} {P Q : α → Prop} {a : α}

theorem Stable.inter (h : S.Stable) (hp : S.Up P) (hq : S.Up Q)
    (dp : S.Dense a P) (dq : S.Dense a Q) :
    S.Dense a (fun u => P u ∧ Q u) := by
  intro x hx ox
  refine h (fun _ _ xy u v g => ⟨hp xy u v g.1, hq xy u v g.2⟩) (dp x hx ox) ?_
  intro u xu ou pu v uv ov
  refine S.map (dq v (hx.trans (xu.trans uv)) ov) ?_
  intro w vw ow qw
  exact ⟨hp (uv.trans vw) ou ow pu, qw⟩

theorem Stable.fin_inter (h : S.Stable) {γ : Type*}
    (s : Finset γ) (F : γ → α → Prop)
    (up : ∀ i ∈ s, S.Up (F i)) (ds : ∀ i ∈ s, S.Dense a (F i)) :
    S.Dense a (fun u => ∀ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x _ ox
    exact S.atRoot ox (by simp)
  | @insert i s hi ih =>
    have inc : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have dt := ih (fun j hj => up j (inc j hj)) (fun j hj => ds j (inc j hj))
    have ut : S.Up (fun u => ∀ j ∈ s, F j u) := by
      intro x y xy ox oy hit j hj
      exact up j (inc j hj) xy ox oy (hit j hj)
    have hd := h.inter (up i (Finset.mem_insert_self _ _)) ut
      (ds i (Finset.mem_insert_self _ _)) dt
    simpa only [Finset.forall_mem_insert] using hd

def empty : System Unit where
  ok := fun _ => True
  big := fun a P => P a
  root := fun _ => trivial
  atRoot := fun _ h => h
  map := fun {a _ _} _h f => f a le_rfl trivial _h

theorem empty_stable : empty.Stable := by
  intro a A B _ h f
  exact f a le_rfl trivial h a le_rfl trivial

theorem Stable.extension (h : S.Stable) (up : S.Up Q) (tree : S.big a P)
    (small : ¬ S.big a Q) :
    ∃ u, a ≤ u ∧ S.ok u ∧ P u ∧ ∃ v, u ≤ v ∧ S.ok v ∧ ¬ S.big v Q := by
  classical
  by_contra bad
  apply small
  refine h up tree ?_
  intro u au ou pu v uv ov
  by_contra smallv
  exact bad ⟨u,au,ou,pu,v,uv,ov,smallv⟩

end System
end Bushy
