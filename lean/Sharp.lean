import Pruning
import LeafExample
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! The finite-color bound with different target widths. -/
namespace Bushy.System
universe u
variable {α : Type u} [Preorder α]

theorem Prunable.weighted {F : ℕ → System α} (h : Prunable F)
    {γ : Type*} (s : Finset γ) (hs : s.Nonempty) (f : γ → α → Prop)
    (a : α) (w : γ → ℕ) {n : ℕ} (width : (∑ i ∈ s, w i) + 1 = n)
    (big : (F n).big a (fun v => ∃ i ∈ s, f i v)) :
    ∃ i ∈ s, (F (w i + 1)).big a (f i) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp at hs
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at width
    by_cases ht : t.Nonempty
    · have parts := h n ((∑ j ∈ t, w j) + 1) (w i + 1)
        (by omega) (by omega) (by omega) (by omega)
      have cover : (F n).big a (fun v => (∃ j ∈ t, f j v) ∨ f i v) := by
        refine (F _).map big ?_
        rintro v _ _ ⟨j,hj,u⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Or.inr u
        · exact Or.inl ⟨j,hj,u⟩
      rcases parts cover with hrest|hlast
      · obtain ⟨j,hj,u⟩ := ih ht rfl hrest
        exact ⟨j,Finset.mem_insert_of_mem hj,u⟩
      · exact ⟨i,Finset.mem_insert_self _ _,hlast⟩
    · have hempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst t
      rw [Finset.sum_empty, Nat.add_zero] at width
      subst n
      refine ⟨i,Finset.mem_insert_self _ _,(F _).map big ?_⟩
      rintro v _ _ ⟨j,hj,u⟩
      have e : j = i := by simpa using hj
      exact e ▸ u

theorem Prunable.optimal_colors {F : ℕ → System α} (h : Prunable F)
    {γ : Type*} (s : Finset γ) (hs : s.Nonempty) (f : γ → α → Prop)
    (a : α) (r : ℕ)
    (big : (F (s.card * r + 1)).big a (fun v => ∃ i ∈ s, f i v)) :
    ∃ i ∈ s, (F (r+1)).big a (f i) := by
  exact h.weighted s hs f a (fun _ => r) (by simp) big

end Bushy.System

namespace Bushy.Example
open Stem

def color {m r : ℕ} (i : Fin m) : Stem (Fin m × Fin r) → Prop
  | start => False
  | tip p => p.1 = i

abbrev wide {γ : Type} (k : ℕ) (P : Stem γ → Prop) (x : Stem γ) :=
  Tree (fun _ => True) (fun _ _ => True) k P x

theorem tip_mem {γ : Type} {k : ℕ} (hk : 0 < k) {P : Stem γ → Prop} {i : γ}
    (h : wide k P (tip i)) : P (tip i) := by
  cases h with
  | leaf _ hit => exact hit
  | node _ s many moves _ =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk many)
    have l := (moves y hy).1
    exact ((ne_of_lt l) (tip_eq l.le).symm).elim

/-- One fewer child per root than the universal bound. The root has
m groups of r tips, so the colors exhaust the tips. -/
theorem fan_cover (m r : ℕ) :
    wide (m*r) (fun x : Stem (Fin m × Fin r) => ∃ i : Fin m, color i x) start := by
  classical
  let e : (Fin m × Fin r) ↪ Stem (Fin m × Fin r) :=
    ⟨tip, fun _ _ h => by cases h; rfl⟩
  refine .node trivial (Finset.univ.map e) (by simp) ?_ ?_
  · intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨start_lt v,trivial⟩
  · intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    exact .leaf trivial ⟨v.1,rfl⟩

theorem fan_small {m r : ℕ} (i : Fin m) :
    ¬ wide (r+1) (color (r:=r) i) start := by
  classical
  intro h
  cases h with
  | leaf _ hit => exact hit
  | node _ s many moves kids =>
    let e : Fin r ↪ Stem (Fin m × Fin r) :=
      ⟨fun x => tip (i,x),fun _ _ h => by cases h; rfl⟩
    have sub : s ⊆ Finset.univ.map e := by
      intro x hx
      cases x with
      | start => exact (lt_irrefl _ (moves _ hx).1).elim
      | tip p =>
        have hp : p.1 = i := tip_mem (Nat.succ_pos r) (kids _ hx)
        refine Finset.mem_map.mpr ⟨p.2,Finset.mem_univ _,?_⟩
        change tip (i,p.2) = tip p
        rw [← hp]
    have bound := Finset.card_le_card sub
    have small : s.card ≤ r := by simpa using bound
    exact (Nat.not_succ_le_self r) (many.trans small)

theorem sharp {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    0 < m*r ∧ wide (m*r) (fun x : Stem (Fin m × Fin r) => ∃ i : Fin m, color i x) start ∧
      ∀ i : Fin m, ¬ wide (r+1) (color (r:=r) i) start :=
  ⟨Nat.mul_pos hm hr,fan_cover m r,fan_small⟩

end Bushy.Example
