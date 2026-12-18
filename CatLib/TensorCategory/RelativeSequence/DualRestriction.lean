/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:21:56 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.BaseChange
public import CatLib.TensorCategory.Module.MixedComparison

/-! # Dominance of restriction in a relative dual sequence -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
variable {L W : Type*} [Category.{v} L] [Category.{v} W]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    {V : DeligneTensorProduct.{v,max (v+1) l} k L M W}
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U] [FiniteAbelianCategory k U]
    [MonoidalLeftAction D L] [LinearModuleCategory D L k]
    [MonoidalLeftAction E U] [LinearModuleCategory E U k]
    {j : D ⥤ E} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    {S : DeligneTensorProduct.{v,max (v+1) l} k Q L U}

open RightExactModuleFunctor MonoidalOpposite
open scoped CategoryTheory.Prod TensorProduct

omit [IsAlgClosed k] [FiniteAbelianCategory k L] [FiniteAbelianCategory k M]
    [FiniteAbelianCategory k W] in
theorem exterior_faithful (V : DeligneTensorProduct.{v,max (v+1) l} k L M W)
    (x : L) (hx : ¬ IsZero x) : (Prod.sectR x M ⋙ V.tensor.obj).Faithful := by
  constructor
  intro m n f g h
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one k
    (show 𝟙 x ≠ 0 from mt (IsZero.iff_id_eq_zero _).mpr hx)
  change V.tensor.obj.map (𝟙 x ×ₘ f) = V.tensor.obj.map (𝟙 x ×ₘ g) at h
  rw [← V.exteriorHomEquiv_tmul,← V.exteriorHomEquiv_tmul] at h
  let r := (TensorProduct.lid k (m ⟶ n)).toLinearMap.comp (a.rTensor (m ⟶ n))
  simpa [r,ha] using congrArg r ((V.exteriorHomEquiv x x m n).injective h)

/-- The standard identifications U = Q ⊠ L ≃ Fun_A(M,L ⊠ M) in (8).
The unit slice is exterior product with x. On it the action of E is
postcomposition by the restricted endofunctor. -/
def RestrictionModel (i : A ⥤ B) [i.Monoidal]
    (V : DeligneTensorProduct.{v,max (v+1) l} k L M W)
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)
    (d : E ≌ DualModuleCategory B W k) : Prop :=
  letI := RestrictAction.action i W
  ∃ R : U ≌ RightExactModuleFunctor A M W k,
    (∀ x : L, Nonempty ((Prod.sectR x M ⋙ V.tensor.obj) ≅
      (R.functor.obj ((slice S).obj x)).obj.toFunctor)) ∧
    ∀ (X : E) (x : L), Nonempty
      (R.functor.obj (X ⊙ₗ (slice S).obj x) ≅
        (precompose W (R.functor.obj ((slice S).obj x))).obj
          ((dualTensorFunctor k i W).obj (d.functor.obj X)).unmop)

theorem transfer_subquotient {C D : Type*} [Category* C] [Category* D]
    {X Y : C} (R : C ≌ D)
    (h : IsSubquotientOf (R.functor.obj X) (R.functor.obj Y)) : IsSubquotientOf X Y := by
  obtain ⟨Z,a,b,ma,eb⟩ := h
  exact ⟨_,R.inverse.map a ≫ (R.unitIso.app Y).inv,
    R.inverse.map b ≫ (R.unitIso.app X).inv,inferInstance,inferInstance⟩

omit [FiniteAbelianCategory k W] [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [LinearModuleCategory D L k] in
theorem RestrictionModel.transitive [i.Full] (ext : Extends j S)
    {d : E ≌ DualModuleCategory B W k} (r : RestrictionModel i V S d)
    (ex : IsExactModuleAction A M) (ew : IsExactModuleAction B W) : TransitiveAction E U := by
  let := RestrictAction.action i W
  obtain ⟨R,c,f⟩ := r
  apply ext.transitive_of_dominant
  intro x t
  let J := R.functor.obj ((slice S).obj x.rep)
  let := exterior_faithful V x.rep (Simple.not_isZero _)
  have fj : J.obj.toFunctor.Faithful := Functor.Faithful.of_iso (c x.rep).some
  obtain ⟨X,h⟩ := MixedRankOne.dominant i J ex ew fj (R.functor.obj t)
  let Z := d.inverse.obj X
  let u := (f Z x.rep).some ≪≫ (precompose W J).mapIso
    ((unmopFunctor _).mapIso ((dualTensorFunctor k i W).mapIso (d.counitIso.app X)))
  obtain ⟨Y,a,b,ma,eb⟩ := h
  exact ⟨Z,transfer_subquotient R ⟨Y,a ≫ u.inv,b,inferInstance,eb⟩⟩

end RelativeSequence
end CatLib
