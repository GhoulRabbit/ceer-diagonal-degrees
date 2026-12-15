import Columns

/-! Finite pruning in dependent systems. A color class is specified
by its predicate on the full tuples. Ties are allowed. -/
namespace Bushy
universe u v
variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

/-- The sharper threshold n + 1 ≥ k + m works in a single tree. -/
theorem Tree.prune {L P Q : β → Prop} {R : β → β → Prop}
    {n k m : ℕ} (width : k + m ≤ n + 1) {b : β}
    (h : Tree L R n (fun v => P v ∨ Q v) b) :
    Tree L R k P b ∨ Tree L R m Q b := by
  classical
  induction h with
  | leaf ok hit =>
    exact hit.elim (fun p => Or.inl (.leaf ok p)) (fun q => Or.inr (.leaf ok q))
  | @node b ok s many moves kids ih =>
    let p := Tree L R k P
    have hc := Finset.filter_card_add_filter_neg_card_eq_card (s := s) p
    by_cases enough : k ≤ (s.filter p).card
    · exact Or.inl (.node ok (s.filter p) enough
        (fun v hv => moves v (Finset.mem_filter.mp hv).1)
        (fun _ hv => (Finset.mem_filter.mp hv).2))
    · have many' : m ≤ (s.filter (fun v => ¬ p v)).card := by omega
      right
      refine .node ok _ many' (fun v hv => moves v (Finset.mem_filter.mp hv).1) ?_
      intro v hv
      obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hv
      exact (ih v hs).resolve_left hn

namespace System

def Split (H L R : System α) : Prop :=
  ∀ ⦃a : α⦄ ⦃P Q : α → Prop⦄, H.big a (fun v => P v ∨ Q v) →
    L.big a P ∨ R.big a Q

theorem empty_split : Split empty empty empty := by
  intro a P Q h
  exact h

/-- The two widths may differ. The last columns have the same
certification and edge predicates, but their source systems differ. -/
theorem Split.append_column {H L R : System α} (hs : Split H L R)
    (C : Column H β) (D : Column L β) (E : Column R β)
    (cd : C.cert = D.cert) (ce : C.cert = E.cert)
    (rd : C.edge = D.edge) (re' : C.edge = E.edge)
    (width : D.k + E.k ≤ C.k + 1) :
    Split (append C) (append D) (append E) := by
  intro z P Q h
  have h' : H.big z.1 (fun u => sectionAt D P z.2 u ∨ sectionAt E Q z.2 u) := by
    refine H.map h.2 ?_
    intro u _ _ tu
    unfold sectionAt
    rw [← cd, ← ce, ← rd, ← re']
    exact Tree.prune (P:=fun v => P (u,v)) (Q:=fun v => Q (u,v)) width tu
  rcases hs h' with p|q
  · exact Or.inl ⟨⟨L.root p,by rw [← cd]; exact h.1.2⟩,p⟩
  · exact Or.inr ⟨⟨R.root q,by rw [← ce]; exact h.1.2⟩,q⟩

theorem Split.union_small {H L R : System α} (hs : Split H L R)
    {P Q : α → Prop} {a : α} (hp : ¬ L.big a P) (hq : ¬ R.big a Q) :
    ¬ H.big a (fun x => P x ∨ Q x) :=
  fun h => (hs h).elim hp hq

/-- All positive thresholds in a family share the same legal domain.
The index zero is unused. -/
def Prunable (F : ℕ → System α) : Prop :=
  ∀ n k m : ℕ, 0 < n → 0 < k → 0 < m → k + m ≤ n + 1 →
    Split (F n) (F k) (F m)

theorem empty_prunable : Prunable (fun _ => empty) := by
  intro _ _ _ _ _ _ _
  exact empty_split

theorem Prunable.append_column {F : ℕ → System α} (h : Prunable F)
    (C : ∀ k, Column (F k) β)
    (cert : ∀ i j, (C i).cert = (C j).cert)
    (edge : ∀ i j, (C i).edge = (C j).edge)
    (width : ∀ k, 0 < k → (C k).k = k) :
    Prunable (fun k => append (C k)) := by
  intro n k m hn hk hm hw
  exact (h n k m hn hk hm hw).append_column (C n) (C k) (C m)
    (cert n k) (cert n m) (edge n k) (edge n m)
    (by rw [width n hn,width k hk,width m hm]; exact hw)

/-- If m colors cover all leaves of an mk-witness, one color
admits a k-witness. The proof uses only splits on positive indices. -/
theorem Prunable.colors {F : ℕ → System α} (h : Prunable F)
    {γ : Type*} (s : Finset γ) (hs : s.Nonempty) (f : γ → α → Prop)
    (a : α) {k : ℕ} (hk : 0 < k)
    (big : (F (s.card * k)).big a (fun v => ∃ i ∈ s, f i v)) :
    ∃ i ∈ s, (F k).big a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i t hi ih =>
    by_cases ht : t.Nonempty
    · have ht' := Nat.mul_pos (Finset.card_pos.mpr ht) hk
      rw [Finset.card_insert_of_not_mem hi,Nat.succ_mul] at big
      have parts := h (t.card*k+k) (t.card*k) k (by omega) ht' hk (by omega)
      have cover : (F (t.card*k+k)).big a (fun v => (∃ j ∈ t, f j v) ∨ f i v) := by
        refine (F _).map big ?_
        rintro v _ _ ⟨j,hj,u⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Or.inr u
        · exact Or.inl ⟨j,hj,u⟩
      rcases parts cover with hrest|hlast
      · obtain ⟨j,hj,u⟩ := ih ht hrest
        exact ⟨j,Finset.mem_insert_of_mem hj,u⟩
      · exact ⟨i,Finset.mem_insert_self _ _,hlast⟩
    · have hempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst t
      rw [Finset.card_insert_of_not_mem hi, Finset.card_empty, Nat.one_mul] at big
      refine ⟨i,Finset.mem_insert_self _ _,(F k).map big ?_⟩
      rintro v _ _ ⟨j,hj,hv⟩
      have e : j = i := by simpa using hj
      exact e ▸ hv

end System
end Bushy
