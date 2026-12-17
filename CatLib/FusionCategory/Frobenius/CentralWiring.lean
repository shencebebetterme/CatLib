/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:37:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedRows
public import CatLib.FusionCategory.Frobenius.SourceWiring

/-! # The local bound with the cleared rows supplied by the two copies of the center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)

open DiagonalObject NumberField
variable [Fintype (SimpleClass C)] [e.functor.Monoidal] [T.tensor.obj.Monoidal]
    [e.inverse.Monoidal] [e.inverse.Additive] [e.inverse.Linear ℂ]
    (t : ∀ i, Partner L i) (hm : SumFrame.Mates t l w)
    (x : ∀ i, SumFrame L (e.inverse.obj (power (SourceMark.start C) i)))
    (y : SumFrame L (e.inverse.obj (centralGenerator C)))
    (z : SumFrame L (e.inverse.obj (𝟙_ (Center C))))
    (j : ∀ i : SimpleClass (Center C), SumFrame L (e.inverse.obj i.rep))

def wiring : SourceMark.Wiring (forget S T e P) T where
  term i := pairMark S T e P (x i) t
  simple i := pairMark S T e P (j i) t
  gen := mark S T e P y y
  left := mark S T e P y z
  right := mark S T e P z y

include hm in
omit [T.tensor.obj.Monoidal] [e.functor.Monoidal] in
theorem rows_wiring :
    (wiring S T e P t x y z j).Rows (norm S P hp hw hz hd h) δ :=
  fun i => marked_rows S T e P hp hw hz hd h (x i) t hm j

variable (r : PivotalStructure C) (hr : r.IsSpherical)

def Requirements : Prop :=
  let n := norm S P hp hw hz hd h
  let a := wiring S T e P t x y z j
  SourceMark.Coherent n ∧ SourceMark.Central n (forget S T e P) ∧
    (∃ u : SourceMark.Dual (forget S T e P),
      SourceMark.Cups n u ∧ SourceMark.Pivotal n u (delignePivotal ℂ T r)) ∧
    a.Steps n ∧ a.Ends n r

include hm hr in
theorem local_bound (v : FinitePlace (pivotalDimensionField r))
    (he : ∀ a : pivotalDimensionField r, (w (a : ℂ) : ℝ) = v a)
    (ht : HasSphericalCompleteness w) (hu : Function.Surjective w)
    (m : Requirements S T e P hp hw hz hd h t x y z j r) (i : SimpleClass C) :
    v (fieldSumSquares r / simpleDimension r i) ≤ 1 := by
  obtain ⟨c,b,⟨u,hc,hv⟩,hs,ha⟩ := m
  exact (wiring S T e P t x y z j).local_bound (norm S P hp hw hz hd h) r u c hc b hr
    v he ht hu (hasSums S P hp hw hz hd h) hv hz hs
    (rows_wiring S T e P hp hw hz hd h t hm x y z j) ha i

end CatLib.Frobenius.CentralLift
