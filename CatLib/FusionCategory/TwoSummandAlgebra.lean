/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 11:38:32 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.TensorCategory.Module.RegularModuleHom
public import CatLib.TensorCategory.Module.ModuleSemisimplicity
public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Uniqueness of algebras on the sum of the unit and a simple

The argument uses the projection of associativity on the nonunit simple.
Rigidity distinguishes the two contractions of adjacent inputs, without
an assumption on a pivotal or unitary structure. See the proof of Theorem
7.1 of *The Morita class of the Fibonacci Hecke category of type A3*.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoSummandAlgebra
open CategoryTheory Limits MonoidalCategory MonObj

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section Adjacent
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {X : C}

/-- A nonzero cap on a simple of FP dimension greater than one gives
different maps by contracting the first two and the last two inputs.
Transposing the latter gives an isomorphism, whereas transposing the
former gives a map that factors through the unit. -/
theorem adjacent_ne [Simple X] (dim : 1 < fusionFPDim k X) {p : X ⊗ X ⟶ 𝟙_ C} (nz : p ≠ 0) :
    p ▷ X ≫ (λ_ X).hom ≠ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom := by
  let t := tensorRightHomEquiv X X (Xᘁ) (𝟙_ C) p
  have tn : t ≠ 0 :=
    (map_ne_zero_iff (tensorRightHomLinearEquiv k X X (Xᘁ) (𝟙_ C))
      (LinearEquiv.injective _)).mpr nz
  let : Simple (Xᘁ : C) := simple_rightDual k _
  let : Simple ((𝟙_ C) ⊗ (Xᘁ : C)) := Simple.of_iso (λ_ (Xᘁ : C))
  let : IsIso t := isIso_of_hom_simple tn
  let adj (Y Z : C) := tensorRightHomEquiv Y X (Xᘁ) Z
  have r : adj (X ⊗ X) (X ⊗ (𝟙_ C)) ((α_ X X X).hom ≫ X ◁ p) =
      (𝟙 X ⊗ₘ t) ≫ (α_ X (𝟙_ C) (Xᘁ : C)).inv := by
    apply (adj _ _).symm.injective
    dsimp only [adj, t]
    rw [Equiv.symm_apply_apply, tensorRightHomEquiv_tensor, Equiv.symm_apply_apply, id_tensorHom]
  have l : adj (X ⊗ X) X (p ▷ X ≫ (λ_ X).hom) = p ≫ adj (𝟙_ C) X (λ_ X).hom := by
    apply (adj _ _).symm.injective
    dsimp only [adj]
    rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  intro e
  have eq := congrArg (adj (X ⊗ X) X) e
  rw [l, ← Category.assoc, show adj (X ⊗ X) X
    (((α_ X X X).hom ≫ X ◁ p) ≫ (ρ_ X).hom) =
      adj (X ⊗ X) (X ⊗ (𝟙_ C)) ((α_ X X X).hom ≫ X ◁ p) ≫ (ρ_ X).hom ▷ (Xᘁ : C)
        from tensorRightHomEquiv_naturality _ _, r] at eq
  let : Mono (p ≫ adj (𝟙_ C) X (λ_ X).hom) := by rw [eq]; infer_instance
  let : Mono p := mono_of_mono p (adj (𝟙_ C) X (λ_ X).hom)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : IsIso p := isIso_of_mono_of_nonzero nz
  have bad := fusionFPDim_iso k (asIso p)
  rw [fusionFPDim_tensor, fusionFPDim_unit] at bad
  nlinarith

end Adjacent

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C] {X : C}

/-- An actual algebra with a chosen splitting `𝟙 ⊞ X` identifying its unit
with the first inclusion. -/
structure Splitting (A : Mon C) (X : C) where
  iso : A.X ≅ (𝟙_ C) ⊞ X
  unit : η[A.X] ≫ iso.hom = biprod.inl

namespace Splitting
variable {A B : Mon C} (S : Splitting A X) (T : Splitting B X)

def inc : X ⟶ A.X := biprod.inr ≫ S.iso.inv
def scalar : A.X ⟶ 𝟙_ C := S.iso.hom ≫ biprod.fst
def proj : A.X ⟶ X := S.iso.hom ≫ biprod.snd

@[reassoc (attr := simp)] theorem unit_scalar : η[A.X] ≫ S.scalar = 𝟙 _ := by
  rw [scalar, ← Category.assoc, S.unit, biprod.inl_fst]

@[reassoc (attr := simp)] theorem unit_proj : η[A.X] ≫ S.proj = 0 := by
  rw [proj, ← Category.assoc, S.unit, biprod.inl_snd]

@[reassoc (attr := simp)] theorem inc_scalar : S.inc ≫ S.scalar = 0 := by
  simp [inc, scalar]

@[reassoc (attr := simp)] theorem inc_proj : S.inc ≫ S.proj = 𝟙 _ := by
  simp [inc, proj]

theorem total : S.scalar ≫ η[A.X] + S.proj ≫ S.inc = 𝟙 A.X := by
  apply (cancel_mono S.iso.hom).mp
  simp only [Preadditive.add_comp, Category.assoc, S.unit, inc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, scalar, proj]
  rw [← Preadditive.comp_add, biprod.total, Category.comp_id]

/-- The coefficient with output in the tensor unit. -/
def cap : X ⊗ X ⟶ 𝟙_ C := (S.inc ⊗ₘ S.inc) ≫ μ[A.X] ≫ S.scalar

/-- The coefficient with output in the other summand. -/
def trivalent : X ⊗ X ⟶ X := (S.inc ⊗ₘ S.inc) ≫ μ[A.X] ≫ S.proj

theorem product : (S.inc ⊗ₘ S.inc) ≫ μ[A.X] = S.cap ≫ η[A.X] + S.trivalent ≫ S.inc := by
  simp only [cap, trivalent, Category.assoc, ← Preadditive.comp_add, S.total, Category.comp_id]

variable [MonoidalPreadditive C]

private theorem left_project :
    (((S.inc ⊗ₘ S.inc) ≫ μ[A.X]) ⊗ₘ S.inc) ≫ μ[A.X] ≫ S.proj =
      S.cap ▷ X ≫ (λ_ X).hom + S.trivalent ▷ X ≫ S.trivalent := by
  rw [S.product]
  have add {Y : C} (f g : Y ⟶ A.X) :
      (f + g) ⊗ₘ S.inc = (f ⊗ₘ S.inc) + (g ⊗ₘ S.inc) := by
    simp only [tensorHom_def, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
  rw [add, Preadditive.add_comp, ← whiskerRight_comp_tensorHom_assoc,
    ← whiskerRight_comp_tensorHom_assoc S.trivalent, MonObj.one_mul_hom_assoc, S.inc_proj,
    Category.comp_id]
  rfl

private theorem right_project :
    (S.inc ⊗ₘ ((S.inc ⊗ₘ S.inc) ≫ μ[A.X])) ≫ μ[A.X] ≫ S.proj =
      X ◁ S.cap ≫ (ρ_ X).hom + X ◁ S.trivalent ≫ S.trivalent := by
  rw [S.product]
  have add {Y : C} (f g : Y ⟶ A.X) :
      S.inc ⊗ₘ (f + g) = (S.inc ⊗ₘ f) + (S.inc ⊗ₘ g) := by
    simp only [tensorHom_def', MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  rw [add, Preadditive.add_comp, ← whiskerLeft_comp_tensorHom_assoc,
    ← whiskerLeft_comp_tensorHom_assoc S.inc S.trivalent, MonObj.mul_one_hom_assoc, S.inc_proj,
    Category.comp_id]
  rfl

/-- The nonunit output of associativity on three nonunit inputs. -/
theorem associativity :
    S.cap ▷ X ≫ (λ_ X).hom + S.trivalent ▷ X ≫ S.trivalent =
      (α_ X X X).hom ≫ (X ◁ S.cap ≫ (ρ_ X).hom + X ◁ S.trivalent ≫ S.trivalent) := by
  rw [← S.left_project, ← S.right_project, ← tensorHom_comp_whiskerRight_assoc,
    MonObj.mul_assoc_assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

/-- Equating the two ways to contract a triple of inputs isolates
a linear expression in the cap and a quadratic one in the trivalent. -/
theorem difference :
    S.cap ▷ X ≫ (λ_ X).hom - (α_ X X X).hom ≫ X ◁ S.cap ≫ (ρ_ X).hom =
      (α_ X X X).hom ≫ X ◁ S.trivalent ≫ S.trivalent - S.trivalent ▷ X ≫ S.trivalent := by
  rw [sub_eq_sub_iff_add_eq_add]
  rw [add_comm ((α_ X X X).hom ≫ X ◁ S.trivalent ≫ S.trivalent)]
  simpa only [Preadditive.comp_add] using S.associativity

omit [MonoidalPreadditive C] in
private theorem ext_map (F : C ⥤ C) [F.Additive] {Y : C} {f g : F.obj A.X ⟶ Y}
    (h₀ : F.map η[A.X] ≫ f = F.map η[A.X] ≫ g)
    (h₁ : F.map S.inc ≫ f = F.map S.inc ≫ g) : f = g := by
  have h := congrArg F.map S.total
  rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at h
  rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₀, h₁]

private theorem ext_tensor {Y : C} {f g : A.X ⊗ A.X ⟶ Y}
    (left : ∀ {Z : C} (v : Z ⟶ A.X), (η[A.X] ⊗ₘ v) ≫ f = (η[A.X] ⊗ₘ v) ≫ g)
    (right : (S.inc ⊗ₘ η[A.X]) ≫ f = (S.inc ⊗ₘ η[A.X]) ≫ g)
    (both : (S.inc ⊗ₘ S.inc) ≫ f = (S.inc ⊗ₘ S.inc) ≫ g) : f = g := by
  apply S.ext_map (tensorRight A.X)
  · simpa only [tensorHom_id] using! left (𝟙 A.X)
  apply S.ext_map (tensorLeft X)
  · simpa only [tensorHom_def', Category.assoc] using! right
  · simpa only [tensorHom_def', Category.assoc] using! both

section Scale
variable {k : Type*} [Field k] [Linear k C]

/-- The map which fixes the unit and multiplies the other summand by `r`. -/
def scaleMap (r : k) : A.X ⟶ B.X := S.scalar ≫ η[B.X] + r • (S.proj ≫ T.inc)

omit [MonoidalPreadditive C] in
@[reassoc (attr := simp)] theorem unit_scale (r : k) :
    η[A.X] ≫ S.scaleMap T r = η[B.X] := by
  simp [scaleMap, Preadditive.comp_add, Linear.comp_smul]

omit [MonoidalPreadditive C] in
@[reassoc (attr := simp)] theorem inc_scale (r : k) :
    S.inc ≫ S.scaleMap T r = r • T.inc := by
  simp [scaleMap, Preadditive.comp_add, Linear.comp_smul]

omit [MonoidalPreadditive C] in
private theorem scale_cancel {r s : k} (hr : r * s = 1) :
    S.scaleMap T r ≫ T.scaleMap S s = 𝟙 _ := by
  apply S.ext_map (𝟭 C)
  · simp
  · simp [Linear.smul_comp, smul_smul, hr]

variable [MonoidalLinear k C]

/-- Compatible rescalings of the unit and nonunit channels give a monoid
isomorphism. The exponents two and one account for the two inputs and
the possible nonunit output. -/
theorem iso_of_scale {r : k} (hr : r ≠ 0)
    (p : S.cap = (r ^ 2) • T.cap) (q : S.trivalent = r • T.trivalent) : Nonempty (A ≅ B) := by
  let e : A.X ≅ B.X :=
    ⟨S.scaleMap T r, T.scaleMap S r⁻¹, S.scale_cancel T (mul_inv_cancel₀ hr),
      T.scale_cancel S (inv_mul_cancel₀ hr)⟩
  refine ⟨Mon.mkIso e (S.unit_scale T r) ?_⟩
  change μ[A.X] ≫ S.scaleMap T r = (S.scaleMap T r ⊗ₘ S.scaleMap T r) ≫ μ[B.X]
  apply S.ext_tensor
  · intro Z v
    rw [MonObj.one_mul_hom_assoc, tensorHom_comp_tensorHom_assoc, S.unit_scale, MonObj.one_mul_hom]
  · rw [MonObj.mul_one_hom_assoc, tensorHom_comp_tensorHom_assoc, S.unit_scale, MonObj.mul_one_hom]
  · rw [← Category.assoc, S.product, tensorHom_comp_tensorHom_assoc, S.inc_scale]
    have t : (r • T.inc) ⊗ₘ (r • T.inc) = (r ^ 2) • (T.inc ⊗ₘ T.inc) := by
      simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, pow_two]
    rw [t, Linear.smul_comp, T.product, smul_add, Preadditive.add_comp, Category.assoc,
      S.unit_scale, Category.assoc, S.inc_scale, p, q, Linear.smul_comp, Linear.smul_comp,
      Linear.comp_smul, smul_smul, pow_two]

end Scale

end Splitting
end CatLib.TwoSummandAlgebra

namespace CatLib.TwoSummandAlgebra.Splitting
open CategoryTheory Limits MonoidalCategory MonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {X : C} [Simple X] {A B : Mon C}
    (S : Splitting A X) (T : Splitting B X)

/-- The nonunit coefficient must be nonzero because otherwise associativity
would identify the two adjacent cap contractions. -/
theorem trivalent_ne_zero (dim : 1 < fusionFPDim k X) (hp : S.cap ≠ 0) :
    S.trivalent ≠ 0 := by
  intro z
  apply adjacent_ne k dim hp
  simpa [z] using S.associativity

/-- If the two channels have dimension one, the ratio of the caps must
be the square of the ratio of the trivalents. -/
theorem exists_scale (dim : 1 < fusionFPDim k X)
    (pdim : Module.finrank k (X ⊗ X ⟶ 𝟙_ C) = 1)
    (qdim : Module.finrank k (X ⊗ X ⟶ X) = 1)
    (hp : S.cap ≠ 0) (ht : T.cap ≠ 0) :
    ∃ r : k, r ≠ 0 ∧ S.cap = r ^ 2 • T.cap ∧ S.trivalent = r • T.trivalent := by
  obtain ⟨s,ps⟩ := exists_smul_eq_of_finrank_eq_one pdim ht S.cap
  obtain ⟨r,qr⟩ := exists_smul_eq_of_finrank_eq_one qdim (T.trivalent_ne_zero k dim ht) S.trivalent
  have nz : r ≠ 0 := by
    rintro rfl
    exact S.trivalent_ne_zero k dim hp (by simpa using qr.symm)
  let diff := T.cap ▷ X ≫ (λ_ X).hom - (α_ X X X).hom ≫ X ◁ T.cap ≫ (ρ_ X).hom
  have nd : diff ≠ 0 := sub_ne_zero.mpr (adjacent_ne k dim ht)
  have same : s • diff = (r ^ 2) • diff := by
    have eq := S.difference
    rw [← ps, ← qr] at eq
    unfold diff
    conv_rhs => rw [T.difference]
    simpa only [smul_sub, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, pow_two] using eq
  have sr : s = r ^ 2 := by
    have z : (s - r ^ 2) • diff = 0 := by rw [sub_smul, same, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right nd)
  exact ⟨r, nz, ps.symm.trans (by rw [sr]), qr.symm⟩

/-- Theorem 7.1, uniqueness of the algebra step. Two algebras admitting
normalized splittings on `𝟙 ⊞ X` and having nonzero unit channels are
isomorphic when both fusion multiplicities are one and `FPdim(X) > 1`. -/
theorem nonempty_iso (dim : 1 < fusionFPDim k X)
    (pdim : Module.finrank k (X ⊗ X ⟶ 𝟙_ C) = 1)
    (qdim : Module.finrank k (X ⊗ X ⟶ X) = 1)
    (hp : S.cap ≠ 0) (ht : T.cap ≠ 0) : Nonempty (A ≅ B) := by
  obtain ⟨r,nz,p,q⟩ := S.exists_scale k T dim pdim qdim hp ht
  exact S.iso_of_scale T nz p q

private theorem from_unit_zero (dim : 1 < fusionFPDim k X) (g : 𝟙_ C ⟶ X) : g = 0 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  by_contra ne
  let : IsIso g := isIso_of_hom_simple ne
  exact dim.ne ((fusionFPDim_unit (C := C) k).symm.trans (fusionFPDim_iso k (asIso g)))

omit [IsAlgClosed k] in
/-- Normalize the unit when the second summand admits no maps from the unit. -/
theorem exists_of_iso_of_unit_orthogonal (hz : ∀ g : 𝟙_ C ⟶ X, g = 0)
    (e : A.X ≅ (𝟙_ C) ⊞ X) :
    Nonempty (Splitting A X) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let u := η[A.X] ≫ e.hom ≫ biprod.fst
  have z := hz (η[A.X] ≫ e.hom ≫ biprod.snd)
  have nz : u ≠ 0 := by
    intro hu
    have eq : η[A.X] ≫ e.hom = 0 := by
      apply biprod.hom_ext
      · rw [Category.assoc, zero_comp]
        exact hu
      · rw [Category.assoc, zero_comp]
        exact z
    have zero : η[A.X] = 0 := (cancel_mono e.hom).mp (by simpa using eq)
    have id : 𝟙 A.X = 0 := by
      rw [← (λ_ A.X).inv_hom_id, ← MonObj.one_mul, zero]
      simp
    have ht := congrArg (fun f => biprod.inr ≫ e.inv ≫ f ≫ e.hom ≫ biprod.snd) id
    exact id_nonzero X (by simpa using ht)
  let : IsIso u := isIso_of_hom_simple nz
  refine ⟨e ≪≫ biprod.mapIso (asIso u).symm (Iso.refl X), ?_⟩
  apply biprod.hom_ext
  · simp only [Iso.trans_hom, Category.assoc, biprod.mapIso_hom, biprod.map_fst,
      biprod.inl_fst, Iso.symm_hom, asIso_inv]
    simpa only [u, Category.assoc] using IsIso.hom_inv_id u
  · simp [z]

/-- Any carrier isomorphism with `𝟙 ⊞ X` can be adjusted to identify the
unit map with the first inclusion. -/
theorem exists_of_iso (dim : 1 < fusionFPDim k X) (e : A.X ≅ (𝟙_ C) ⊞ X) :
    Nonempty (Splitting A X) :=
  exists_of_iso_of_unit_orthogonal k (from_unit_zero k dim) e

/-- Connectedness is automatic for this carrier. -/
theorem connected (dim : 1 < fusionFPDim k X) (e : A.X ≅ (𝟙_ C) ⊞ X) :
    Module.finrank k (𝟙_ C ⟶ A.X) = 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  obtain ⟨P⟩ := exists_of_iso k dim e
  have nz : η[A.X] ≠ 0 := by
    intro z
    exact id_nonzero (𝟙_ C) (by rw [← P.unit_scalar, z, zero_comp])
  apply (finrank_eq_one_iff_of_nonzero' _ nz).mpr
  intro f
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id k (f ≫ P.scalar)
  refine ⟨a, ?_⟩
  have eq := congrArg (fun g => f ≫ g) P.total
  simp only [Preadditive.comp_add, ← Category.assoc, ← ha, Linear.smul_comp, Category.id_comp,
    from_unit_zero k dim (f ≫ P.proj), zero_comp, add_zero, Category.comp_id] at eq
  exact eq

omit [IsAlgClosed k] in
/-- If the regular module is simple then the unit channel is nonzero.
Otherwise multiplying the inclusion of `X` on the right by `A` gives a nonzero
map into the regular module with image killed by the unit projection. -/
theorem cap_ne_zero_of_regular [Simple (RightModules.regular A.X)] : S.cap ≠ 0 := by
  intro z
  have van : S.inc ▷ A.X ≫ μ[A.X] ≫ S.scalar = 0 := by
    apply S.ext_map (tensorLeft X)
    · change X ◁ η[A.X] ≫ _ = _ ≫ _
      rw [← tensorHom_def'_assoc, MonObj.mul_one_hom_assoc, S.inc_scalar, comp_zero, comp_zero]
    · change X ◁ S.inc ≫ _ = _ ≫ _
      rw [← tensorHom_def'_assoc, comp_zero]
      exact z
  let D := rightModuleMonad A.X
  let R := RightModules.regular A.X
  let b : D.free.obj X ⟶ R := D.free.map S.inc ≫ ⟨R.a, R.assoc.symm⟩
  have nz : b ≠ 0 := by
    intro zero
    have he := congrArg Monad.Algebra.Hom.f zero
    change S.inc ▷ A.X ≫ μ[A.X] = 0 at he
    have eq := MonObj.mul_one_hom S.inc
    rw [tensorHom_def'_assoc, he, comp_zero] at eq
    have zi : S.inc = 0 := (cancel_epi (ρ_ X).hom).mp (by simpa using eq.symm)
    exact id_nonzero X (by rw [← S.inc_proj, zi, zero_comp])
  let : Epi b := epi_of_nonzero_to_simple nz
  let : Epi b.f := D.forget.map_epi b
  have zero : S.scalar = 0 := (cancel_epi b.f).mp (by
    rw [comp_zero]
    change (S.inc ▷ A.X ≫ μ[A.X]) ≫ S.scalar = 0
    rw [Category.assoc, van])
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact id_nonzero (𝟙_ C) (by rw [← S.unit_scalar, zero, comp_zero])

theorem cap_ne_zero_of_separable (dim : 1 < fusionFPDim k X)
    (sep : IsSeparableAlgebraObject A.X) : S.cap ≠ 0 := by
  let := RightModules.simple_regular_of_finrank_one k A.X
    (RightModules.semisimple_of_fusion k sep _) (connected k dim S.iso)
  exact S.cap_ne_zero_of_regular k

/-- Separable algebras on the given carrier are unique up to algebra
isomorphism. Neither a chosen unit normalization nor a nonzero coefficient
is required as an input. -/
theorem nonempty_iso_of_separable (dim : 1 < fusionFPDim k X)
    (pdim : Module.finrank k (X ⊗ X ⟶ 𝟙_ C) = 1)
    (qdim : Module.finrank k (X ⊗ X ⟶ X) = 1)
    (a : A.X ≅ (𝟙_ C) ⊞ X) (b : B.X ≅ (𝟙_ C) ⊞ X)
    (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X) :
    Nonempty (A ≅ B) := by
  obtain ⟨P⟩ := exists_of_iso k dim a
  obtain ⟨Q⟩ := exists_of_iso k dim b
  exact P.nonempty_iso k Q dim pdim qdim (P.cap_ne_zero_of_separable k dim sa)
    (Q.cap_ne_zero_of_separable k dim sb)

end CatLib.TwoSummandAlgebra.Splitting
