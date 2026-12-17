/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:41:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardPresentation
public import CatLib.FusionCategory.Grading.NeutralCancellation
public import CatLib.FusionCategory.Grading.Obstruction
public import CatLib.TensorCategory.Module.RelativeDeligneDominance

/-! # Realizing Brauer–Picard multiplications

The relative product forces every simple in degree `g*h` to be a summand of
a pure product. In particular, dominance at the unit is automatic. After
choosing a neutral tensor identification and solving the pentagon, the
resulting extension realizes the specified multiplication functors.

See ENO, *Fusion categories and homotopy theory*, §§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.Presentation
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {H B : Type (u+1)}
  [Category.{u} H] [Preadditive H] [Linear k H] [Category.{u} B] [FusionCategory k B]
  {A : TensorReassociation H} {D : A.GradedStructure k G}
  {P : PicardMultiplication k G B} (F : P.Presentation D)

include F in
/-- Every Schur object of degree `g*h` splits off a pure product of the
prescribed degrees. The proof uses the universal property on transformations. -/
theorem exists_retract (g h : G) (Z : H) (hz : D.grade Z = g*h)
    (schur : Function.Bijective (algebraMap k (End Z))) :
    ∃ X Y : H, D.grade X = g ∧ D.grade Y = h ∧ Nonempty (Retract Z (A.tensor X Y)) := by
  obtain ⟨m,⟨e⟩⟩ := F.exhaustive _ Z hz
  let J := F.ι (g*h)
  have s : Simple m := ((P.piece (g*h)).semisimple m).simple_of_scalar_end k
    ((bijective_algebraMap_end_map_iff k J (Functor.FullyFaithful.ofFullyFaithful _) m).mp
      (bijective_algebraMap_end_of_iso e.symm schur))
  obtain ⟨x,y,⟨r⟩⟩ := (P.product g h).toRelativeDeligneTensorProduct.exists_retract_simple_of_semisimple
    (P.piece (g*h)).semisimple m
  exact ⟨(F.ι g).obj x,(F.ι h).obj y,F.degree g x,F.degree h y,
    ⟨(Retract.ofIso e.symm).trans ((r.map J).trans
      (Retract.ofIso ((F.multiplication g h).app (x,y))))⟩⟩

variable [IsAlgClosed k] (N : D.NeutralTensor B)

/-- The neutral tensor identification and the product presentations suffice
to supply the finite models, both cancellation maps, and the unit retracts.
For the two cancellations use the products of degrees `(1,g)` and `(g,1)`. -/
def extensionData : D.ExtensionData B where
  toNeutralTensor := N
  models := F.model
  cancelLeft := by
    let s := GradedAdjoints.schurGenerators k D.grade D.orthogonal F.model
    apply N.cancelLeftOfDominance s
    intro i
    obtain ⟨X,Y,hx,_,r⟩ := F.exists_retract 1 _ (s.obj i) (one_mul _).symm (s.scalars i)
    exact ⟨X,Y,hx,r⟩
  cancelRight := by
    let s := GradedAdjoints.schurGenerators k D.grade D.orthogonal F.model
    apply N.cancelRightOfDominance s
    intro i
    obtain ⟨X,Y,_,hy,r⟩ := F.exists_retract _ 1 (s.obj i) (mul_one _).symm (s.scalars i)
    exact ⟨X,Y,hy,r⟩
  cover g := F.exists_retract g⁻¹ g _ ((N.neutral _).trans (inv_mul_cancel g).symm)
    N.unit_scalars

/-- Any realization of the corrected associator carries the original
bimodule product on `M_g × M_h` to the actual tensor bifunctor. -/
def productIso {a : G → G → G → kˣ} (r : D.FusionRealization a) (g h : G) :
    (P.product g h).tensor.obj.toFunctor ⋙ (F.ι (g*h) ⋙ r.F) ≅
      ((F.ι g ⋙ r.F).prod (F.ι h ⋙ r.F)) ⋙ tensor r.C :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (F.multiplication g h) r.F ≪≫
    NatIso.ofComponents (fun X => (r.μ ((F.ι g).obj X.1) ((F.ι h).obj X.2)).symm) (by
      intro X Y f
      let p := r.μ ((F.ι g).obj X.1) ((F.ι h).obj X.2)
      let q := r.μ ((F.ι g).obj Y.1) ((F.ι h).obj Y.2)
      change r.F.map (A.map ((F.ι g).map f.1) ((F.ι h).map f.2)) ≫ q.inv =
        p.inv ≫ (r.F.map ((F.ι g).map f.1) ⊗ₘ r.F.map ((F.ι h).map f.2))
      apply (cancel_epi p.hom).mp
      apply (cancel_mono q.hom).mp
      rw [Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (r.natural _ _).symm)

variable [Finite G] (j : D.Correction)

/-- Reconstruction recovers each original bimodule carrier as the corresponding
homogeneous subcategory by an additive linear equivalence. -/
def pieceEquivalence (g : G) : (P.piece g).carrier ≌
    ((F.extensionData N).system j).grading.Component g :=
  (F.equiv g).trans (((F.extensionData N).system j).fiberEquivalence g)

instance (g : G) : (F.pieceEquivalence N j g).functor.Additive :=
  inferInstanceAs ((F.equiv g).functor ⋙
    (((F.extensionData N).system j).fiberEquivalence g).functor).Additive

instance (g : G) : (F.pieceEquivalence N j g).functor.Linear k :=
  inferInstanceAs (((F.equiv g).functor ⋙
    (((F.extensionData N).system j).fiberEquivalence g).functor).Linear k)

/-- The functor on each input piece, now landing in the reconstructed category. -/
abbrev embed (g : G) : (P.piece g).carrier ⥤ ((F.extensionData N).system j).Total :=
  (F.pieceEquivalence N j g).functor ⋙
    (((F.extensionData N).system j).grading.component k _ g).ι

/-- The natural isomorphism between the specified multiplication and tensoring
the images, for the category constructed from the correction `j`. -/
def multiplicationIso (g h : G) :
    (P.product g h).tensor.obj.toFunctor ⋙ F.embed N j (g*h) ≅
      ((F.embed N j g).prod (F.embed N j h)) ⋙ tensor ((F.extensionData N).system j).Total :=
  F.productIso ((F.extensionData N).realization j) g h

variable {M : Type*} [Category* M] [MonoidalCategory M] [MonoidalLeftAction M H]
  (Q : D.ModulePresentation M)

include F N in
/-- For a homogeneous presentation of a normalized bimodule multiplication
and module lifts of the pentagon edges, `O₄ = 0` iff there is a graded fusion
realization after scalar adjustment. No rigidity or dominance is assumed on `H`. -/
theorem obstruction₄_eq_zero_iff :
    Q.obstruction₄ = 0 ↔ ∃ a, Nonempty (D.FusionRealization a) :=
  Q.obstruction₄_eq_zero_iff_realizable (F.extensionData N)

end CatLib.PicardMultiplication.Presentation
