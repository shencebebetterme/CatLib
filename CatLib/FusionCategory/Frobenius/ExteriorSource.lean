/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:50:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorLattice
public import CatLib.FusionCategory.Frobenius.PresentedMoves
public import CatLib.CategoryTheory.Abelian.DeligneSimple

/-! # Source norms on sums of exterior words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Module Limits
open scoped NNReal Classical TensorProduct CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory k C] [FusionCategory k E]
    {I S : Type}
    (T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal] (L : I → C)
local notation "J" => T.tensor.obj



variable [IsAlgClosed k]

/-- The list of generators can also contain nonsimple objects. -/
def Presentations.ofSimpleWords [Fintype (SimpleClass C)]
    (s : SimpleClass C → FusionTree I) (e : ∀ i, (s i).obj L ≅ i.rep) :
    Presentations k L where
  frame X :=
    let t := BlockFrame.ofSimpleBases (k := k) (X := X)
      (fun i => Module.finBasis k (i.rep ⟶ X))
    { size := t.size
      label := fun i => s (t.label i)
      ι := fun i => (e (t.label i)).hom ≫ t.ι i
      π := fun i => t.π i ≫ (e (t.label i)).inv
      diag := by
        intro i
        rw [Category.assoc, ← Category.assoc (t.ι i), t.diag, Category.id_comp, Iso.hom_inv_id]
      off := by
        intro i j hne
        rw [Category.assoc, ← Category.assoc (t.ι i), t.off i j hne, zero_comp, comp_zero]
      total := by
        simp only [Category.assoc,Iso.inv_hom_id_assoc]
        exact t.total }

namespace Exterior
variable [∀ i, Simple (L i)] (hc : Function.Surjective (fun i => SimpleClass.of (L i)))

include hc in
omit [T.tensor.obj.Monoidal] in
theorem covers (Z : E) [Simple Z] :
    ∃ s : Words I, Nonempty (s.obj (line T L) ≅ Z) := by
  obtain ⟨X,Y,_,_,⟨e⟩⟩ := T.exists_iso_simple_pair (split_of_isAlgClosed C k) Z
  let : Simple (unmop Y) := simple_obj (unmopEquiv C).functor Y
  obtain ⟨i,hi⟩ := hc (SimpleClass.of X)
  obtain ⟨j,hj⟩ := hc (SimpleClass.of (unmop Y))
  obtain ⟨a⟩ := SimpleClass.of_eq_iff.mp hi
  obtain ⟨b⟩ := SimpleClass.of_eq_iff.mp hj
  exact ⟨leaf (leaf i,leaf j),⟨(J).mapIso (a.prod ((mopFunctor C).mapIso b)) ≪≫ e⟩⟩

variable [Fintype (SimpleClass E)]

def presentations : Presentations k (line T L) :=
  Presentations.ofSimpleWords (k := k) (line T L)
    (fun i => (covers T L hc i.rep).choose)
    (fun i => (covers T L hc i.rep).choose_spec.some)

variable {L} {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice k L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)

def sourceNorm :
    SourceNorm ((presentations T L hc).pivot (delignePivotal k T p)) w :=
  (presentations T L hc).sourceNorm hw (pow_ne_zero 2 hz)
    (by rw [map_pow,sq]; exact mul_le_one' hd hd) (word_lattice T hp hw h)

include hp hw hz hd h in
theorem supports : (presentations T L hc).Supports (moves T l w) (δ ^ 2)
    (sourceNorm T hc hp hw hz hd h) :=
  (presentations T L hc).supports hw (pow_ne_zero 2 hz)
    (by rw [map_pow,sq]; exact mul_le_one' hd hd) (word_lattice T hp hw h)

end Exterior
end CatLib.Frobenius.FusionTree
