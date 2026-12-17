/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:02:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralEnds
public import CatLib.FusionCategory.Frobenius.MarkedPlaces

/-! # Eliminating the choice of power presentations and all diagonal wire estimates -/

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
open Functor.LaxMonoidal Functor.Monoidal
variable [e.functor.Monoidal] [e.inverse.Monoidal] [e.counit.IsMonoidal]
    [T.tensor.obj.Monoidal] {A B Z U : Center C}
    (x : SumFrame L (e.inverse.obj A)) (y : SumFrame L (e.inverse.obj B))
    (z : SumFrame L (e.inverse.obj Z)) (u : SumFrame L (e.inverse.obj U))

open DiagonalObject SumFrame
variable {s : FusionTree I} (v : s.obj L ≅ 𝟙_ D) (ac : Associators L l w)
    (ub : Unitors s v l w) (t : ∀ i, Partner L i) (ct : DualBounds t v l w)
    (r : PivotalStructure C)
local notation "F" => e.inverse
local notation "ax" => dualImage (F) t A x
local notation "xx" => product (F) ax x
local notation "oo" => neutral (F) v
local notation "nn" => CentralLift.norm S P hp hw hz hd h

variable [Fintype (SimpleClass C)]
    (a : SumFrame L (e.inverse.obj (centralGenerator C)))
    (j : ∀ i : SimpleClass (Center C), SumFrame L (e.inverse.obj i.rep))

def Structural : Prop :=
  SourceMark.Central nn (forget S T e P) ∧
    ∃ d : SourceMark.Dual (forget S T e P),
      SourceMark.Cups nn d ∧ SourceMark.Pivotal nn d (delignePivotal ℂ T r)

include ac ub ct j in
theorem fitted (c : SourceMark.Coherent nn) (s : Structural S T e P hp hw hz hd h r)
    (piv : Small (F) a (dualImage (F) t ((centralGenerator C)ᘁ : Center C)
      (dualImage (F) t (centralGenerator C) a)) h ((centerPivotal r).iso.app (centralGenerator C)).hom) :
    Fitted S T e hp hw hz hd h t r := by
  let b := product (F) (dualImage (F) t (centralGenerator C) a) a
  exact ⟨P,powers e b,a,oo,j,c,s.1,s.2,steps S T e P hp hw hz hd h v ac ub t ct b a oo j,
    good_entrance S T e P hp hw hz hd h a v ac ub t ct r piv,
    good_exit S T e P hp hw hz hd h a v ub c⟩

end CatLib.Frobenius.CentralLift
