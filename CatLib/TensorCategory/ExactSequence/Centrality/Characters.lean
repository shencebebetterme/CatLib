/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:06:48 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Orbit
public import CatLib.TensorCategory.ExactSequence.Central.Adjoints

/-! # Characters of the trivialized induced algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace KernelOrbit
open TensorFunctor Functor.LaxMonoidal Functor.Monoidal Functor.OplaxMonoidal
variable {k : Type*} [Field k] {C D G : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [Group G] (r : KernelOrbit k F G)
    {R : D ⥤ C} (b : F ⊣ R) (n : IsNormalTensorFunctor F)
local notation "A" => Mon.X (inducedUnitAlgebra b)
local notation "e" => b.counit.app (𝟙_ D)

def pull {X} (x : tensorKernel F X) (g : G) (f : F.obj X ⟶ 𝟙_ D) :
    F.obj X ⟶ 𝟙_ D :=
  (IsSumOfTensorUnits.dualEquiv k x).symm ((IsSumOfTensorUnits.pairing k _ f).comp (r.move g x))

theorem pull_apply {X} (x : tensorKernel F X) (g : G) (f : F.obj X ⟶ 𝟙_ D)
    (p : 𝟙_ D ⟶ F.obj X) : p ≫ r.pull x g f = r.move g x p ≫ f := by
  apply (IsSumOfTensorUnits.scalar k).injective
  exact LinearMap.congr_fun ((IsSumOfTensorUnits.dualEquiv k x).apply_symm_apply
    ((IsSumOfTensorUnits.pairing k _ f).comp (r.move g x))) p

theorem onUnit (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D} [F.Monoidal] [F.Additive]
    {R : D ⥤ C} (b : F ⊣ R) (n : IsNormalTensorFunctor F) : tensorKernel F (R.obj (𝟙_ D)) :=
  (IsNormalTensorFunctor.iff_right k (leftFromRight b).2 b).mp n

local notation "z" => onUnit k b n

def translate (g : G) : A ⟶ A := b.homEquiv _ _ (r.pull z g e)

theorem translate_eval (g : G) (p : 𝟙_ D ⟶ F.obj (A)) :
    p ≫ F.map (r.translate b n g) ≫ e = r.move g z p ≫ e := by
  rw [← r.pull_apply,translate]
  exact congrArg (p ≫ ·) ((b.homEquiv _ _).symm_apply_apply _)

omit [FiniteTensorCategory k C] [F.Additive] [F.Monoidal] [IsTensorFunctor k F] in
theorem ext {X} (x : tensorKernel F X) {f g : X ⟶ R.obj (𝟙_ D)}
    (w : ∀ p : 𝟙_ D ⟶ F.obj X, p ≫ F.map f ≫ e = p ≫ F.map g ≫ e) : f = g :=
  (b.homEquiv _ _).symm.injective (IsSumOfTensorUnits.ext x w)

theorem translate_one : r.translate b n 1 = 𝟙 (A) := by
  apply ext b z
  intro p
  erw [translate_eval,r.one,F.map_id,id_comp]

theorem translate_mul (g h : G) :
    r.translate b n (g*h) = r.translate b n g ≫ r.translate b n h := by
  apply ext b z
  intro p
  rw [translate_eval,r.mul,F.map_comp,assoc,← assoc p,translate_eval,
    r.natural h z z,assoc,translate_eval]

open UnitHom.Small
open scoped TensorProduct

omit [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [FiniteTensorCategory k C] in
theorem pure_ext (k : Type*) [Field k] {D : Type*} [Category* D] [TensorCategory k D]
    {V W : D} (v : IsSumOfTensorUnits V) (w : IsSumOfTensorUnits W)
    {f g : V ⊗ W ⟶ 𝟙_ D} (h : ∀ (x : 𝟙_ D ⟶ V) (y : 𝟙_ D ⟶ W),
      (λ_ _).inv ≫ (x ⊗ₘ y) ≫ f = (λ_ _).inv ≫ (x ⊗ₘ y) ≫ g) : f = g := by
  let U := functor (C := D) k
  let : IsIso (ε U) := isIso_unitMap k (IsTensorCategory.unit_scalars (C := D) (k := k))
  let : IsIso (μ U V W) := isIso_tensorator_of_sumOfUnits _ v _
  have e' : U.map f = U.map g := by
    apply (cancel_epi (μ U V W)).mp
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a l
    obtain ⟨x,rfl⟩ := (coord k V).surjective a
    obtain ⟨y,rfl⟩ := (coord k W).surjective l
    change U.map f (tensorator k V W _) = U.map g (tensorator k V W _)
    unfold U
    rw [tensorator_coord,map_coord,map_coord,assoc,assoc,h]
  apply (v.tensor w).ext
  intro p
  apply (coord k _).injective
  rw [← map_coord,← map_coord]
  exact ConcreteCategory.congr_hom e' _

instance translate_mon (g : G) : IsMonHom (r.translate b n g) where
  one_hom := by
    apply (b.homEquiv _ _).symm.injective
    change F.map (_ ≫ _) ≫ e = F.map _ ≫ e
    apply (cancel_epi (ε F)).mp
    erw [F.map_comp,assoc,← assoc (ε F),translate_eval,r.natural g (TensorFunctor.kernel k F).unit z,
      r.unit,assoc]
  mul_hom := by
    apply (b.homEquiv _ _).symm.injective
    change F.map (_ ≫ _) ≫ e = F.map (_ ≫ _) ≫ e
    apply (cancel_epi (μ F (A) (A))).mp
    apply pure_ext k z z
    intro x y
    erw [F.map_comp,assoc,← assoc (x ⊗ₘ y),← assoc (λ_ _).inv,
      ← assoc (_ ≫ _),translate_eval,
      r.natural g ((TensorFunctor.kernel k F).tensor z z) z, r.tensor g z z]
    simp only [assoc,F.map_comp,mul_counit,μ_δ_assoc,← μ_natural_assoc]
    erw [μ_δ_assoc,tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc,assoc x,assoc y,translate_eval,translate_eval]

/-- Naturality gives right translations, so we index the left action by inverses. -/
def action : G →* End (inducedUnitAlgebra b) where
  toFun g := End.of ⟨r.translate b n g⁻¹⟩
  map_one' := by
    apply End.ext
    apply Mon.Hom.ext
    change r.translate b n (1 : G)⁻¹ = 𝟙 _
    rw [inv_one,translate_one]
  map_mul' g h := by
    apply End.ext
    apply Mon.Hom.ext
    change r.translate b n (g*h)⁻¹ = r.translate b n h⁻¹ ≫ r.translate b n g⁻¹
    rw [mul_inv_rev,translate_mul]

end KernelOrbit
end CatLib
