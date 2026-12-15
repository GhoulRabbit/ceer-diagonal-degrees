import Systems

/-!
The legal alphabet of the last coordinate can grow when earlier columns
are extended. No totality of a bound program is needed. The only
coherence assumption is preservation of already certified strings.
-/
namespace Bushy.System
universe u v
variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

structure Column (S : System α) (β : Type v) [Preorder β] where
  cert : α → β → Prop
  persist : ∀ ⦃x y⦄, x ≤ y → S.ok x → S.ok y → ∀ v, cert x v → cert y v
  edge : β → β → Prop
  k : ℕ
  positive : 0 < k

variable {S : System α} (C : Column S β)

def sectionAt (B : α × β → Prop) (v : β) (x : α) : Prop :=
  Tree (C.cert x) C.edge C.k (fun w => B (x,w)) v

/-- A witness in the first columns chooses a last tree separately at
every leaf. The whole tuple must be legal at the root as well. -/
def append : System (α × β) where
  ok := fun z => S.ok z.1 ∧ C.cert z.1 z.2
  big := fun z B => (S.ok z.1 ∧ C.cert z.1 z.2) ∧ S.big z.1 (sectionAt C B z.2)
  root := fun h => h.1
  atRoot := fun {_ _} ok hit => ⟨ok,S.atRoot ok.1 (.leaf ok.2 hit)⟩
  map := by
    intro z A B h f
    refine ⟨h.1,S.map h.2 ?_⟩
    intro x zx ox tx
    exact Tree.map tx (fun _ e => e) (fun v zv ov hit =>
      f (x,v) ⟨zx,zv⟩ ⟨ox,ov⟩ hit)

variable {C} {B : α × β → Prop}

theorem section_up (up : (append C).Up B) (v : β) :
    S.Up (sectionAt C B v) := by
  intro x y xy ox oy tx
  exact Tree.map tx (C.persist xy ox oy)
    (fun w _ ow hit => up (show (x,w) ≤ (y,w) from ⟨xy,le_rfl⟩)
        ⟨ox,ow⟩ ⟨oy,C.persist xy ox oy w ow⟩ hit)

/-- Push density back through one finite last tree. The intersections
are over siblings, so the argument does not choose a uniform tree
before the earlier coordinates have been determined. -/
theorem push_density (hs : S.Stable) (up : (append C).Up B)
    {x : α} (ox : S.ok x) {b : β} {P : β → Prop}
    (t : Tree (C.cert x) C.edge C.k P b)
    (leaf : ∀ v, b ≤ v → C.cert x v → P v → S.Dense x (sectionAt C B v)) :
    S.Dense x (sectionAt C B b) := by
  induction t with
  | @leaf v ok hit => exact leaf v le_rfl ok hit
  | @node v ok s many moves kids ih =>
    have ds : ∀ w ∈ s, S.Dense x (sectionAt C B w) := by
      intro w hw
      exact ih w hw (fun z wz => leaf z ((moves w hw).1.le.trans wz))
    have allDense := hs.fin_inter s (sectionAt C B) (fun i _ => section_up up i) ds
    intro y xy oy
    refine S.map (allDense y xy oy) ?_
    intro z yz oz allTrees
    exact Tree.node (C.persist (xy.trans yz) ox oz v ok) s many moves allTrees

/-- The induction step for the arbitrary finite-column extension lemma. -/
theorem Stable.append_column (hs : S.Stable) (C : Column S β) :
    (append C).Stable := by
  intro z A B up tree grow
  refine ⟨tree.1, hs (section_up up z.2) tree.2 ?_⟩
  intro x hx ox tx
  refine push_density hs up ox tx ?_
  intro v hv ov av y xy oy
  have full := grow (x,v) ⟨hx,hv⟩ ⟨ox,ov⟩ av
  exact (full (y,v) ⟨xy,le_rfl⟩ ⟨oy,C.persist xy ox oy v ov⟩).2

theorem further_extension (hs : S.Stable) (C : Column S β)
    {z : α × β} {A B : α × β → Prop}
    (up : (append C).Up B) (tree : (append C).big z A)
    (small : ¬ (append C).big z B) :
    ∃ u, z ≤ u ∧ (append C).ok u ∧ A u ∧
      ∃ v, u ≤ v ∧ (append C).ok v ∧ ¬ (append C).big v B :=
  (hs.append_column C).extension up tree small

end Bushy.System
