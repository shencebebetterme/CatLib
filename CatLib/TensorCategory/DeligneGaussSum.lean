/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TensorCategory.Pivotal.Twist
public import CatLib.CategoryTheory.Semisimple.FullImage
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.FusionSubcategory
public import CatLib.TensorCategory.SimpleClassSum
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.ProdBraided
public import CatLib.TensorCategory.Ribbon
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
/-! # Gauss sums of a Deligne product -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open scoped TensorProduct

universe w v u₁ u₂ u₃

/-- Over a field, the tensor product of two non-zero vectors is not zero. -/
theorem TensorProduct.tmul_ne_zero_of_field {k : Type*} [Field k] {M N : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {x : M} {y : N} (hx : x ≠ 0)
    (hy : y ≠ 0) : x ⊗ₜ[k] y ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k M, φ x ≠ 0 := by
    by_contra hcon
    exact hx ((Module.forall_dual_apply_eq_zero_iff k x).mp (not_exists_not.mp hcon))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k N, ψ y ≠ 0 := by
    by_contra hcon
    exact hy ((Module.forall_dual_apply_eq_zero_iff k y).mp (not_exists_not.mp hcon))
  intro h0
  have h1 : LinearMap.mul' k k (TensorProduct.map φ ψ (x ⊗ₜ[k] y)) = φ x * ψ y := by simp
  rw [h0, map_zero, map_zero] at h1
  exact mul_ne_zero hφ hψ h1.symm

namespace CatLib.TensorCategory

section Bilinear

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

namespace IsDeligneProduct

/-- A functor exhibiting a Deligne product is bilinear on morphisms. -/
theorem exists_bilinear (h : IsDeligneProduct k T) (X X' : C) (Y Y' : D) :
    ∃ B : (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
      ∀ f g, B f g = T.map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact ⟨(TensorProduct.mk k _ _).compr₂ e.toLinearMap, fun f g => he f g⟩

/-- A functor exhibiting a Deligne product is additive in each variable. -/
theorem map_sum_sum (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (f : ι → (X ⟶ X')) (g : κ → (Y ⟶ Y')) :
    T.map (Prod.mkHom (∑ i ∈ s, f i) (∑ j ∈ t, g j)) =
      ∑ i ∈ s, ∑ j ∈ t, T.map (Prod.mkHom (f i) (g j)) := by
  obtain ⟨B, hB⟩ := h.exists_bilinear X X' Y Y'
  simp only [← hB, map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- A functor exhibiting a Deligne product is linear in each variable. -/
theorem map_smul_smul (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} (a b : k)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (a • f) (b • g)) = (a * b) • T.map (Prod.mkHom f g) := by
  obtain ⟨B, hB⟩ := h.exists_bilinear X X' Y Y'
  simp only [← hB, map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a]

/-- The image of a pair of scalar multiples of identities is a scalar multiple of the
identity. -/
theorem map_smul_id_smul_id (h : IsDeligneProduct k T) (a b : k) (X : C) (Y : D) :
    T.map (Prod.mkHom (a • 𝟙 X) (b • 𝟙 Y)) = (a * b) • 𝟙 (T.obj (X, Y)) := by
  rw [h.map_smul_smul]
  exact congrArg _ (T.map_id (X, Y))

/-- If all endomorphisms of `X` and of `Y` are scalar multiples of the identity, so are all
endomorphisms of `T (X, Y)`. -/
theorem exists_eq_smul_id (h : IsDeligneProduct k T) {X : C} {Y : D}
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (hY : ∀ g : Y ⟶ Y, ∃ c : k, g = c • 𝟙 Y)
    (φ : T.obj (X, Y) ⟶ T.obj (X, Y)) : ∃ c : k, φ = c • 𝟙 (T.obj (X, Y)) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    obtain ⟨a, rfl⟩ := hX f
    obtain ⟨b, rfl⟩ := hY g
    exact ⟨a * b, by rw [he, h.map_smul_id_smul_id]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩

/-- If there is no non-zero morphism from `X` to `X'`, there is none from `T (X, Y)` to
`T (X', Y')`. -/
theorem eq_zero_of_left (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (hX : ∀ f : X ⟶ X', f = 0) (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) : φ = 0 := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.inductionOn with
  | tmul f g => rw [hX f, TensorProduct.zero_tmul, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- If there is no non-zero morphism from `Y` to `Y'`, there is none from `T (X, Y)` to
`T (X', Y')`. -/
theorem eq_zero_of_right (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (hY : ∀ g : Y ⟶ Y', g = 0) (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) : φ = 0 := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.inductionOn with
  | tmul f g => rw [hY g, TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- If `X` and `Y` are not zero, `T (X, Y)` is not zero. -/
theorem id_ne_zero (h : IsDeligneProduct k T) {X : C} {Y : D} (hX : 𝟙 X ≠ 0) (hY : 𝟙 Y ≠ 0) :
    𝟙 (T.obj (X, Y)) ≠ 0 := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  intro h0
  have h1 : e (𝟙 X ⊗ₜ[k] 𝟙 Y) = 0 := (he _ _).trans ((T.map_id (X, Y)).trans h0)
  exact TensorProduct.tmul_ne_zero_of_field hX hY (e.map_eq_zero_iff.mp h1)

variable {I J : Type*} {X : I → C} {Y : J → D}

/-- The objects `T (X i, Y j)` of two Hom-orthogonal families form a Hom-orthogonal family. -/
theorem homOrthogonal (h : IsDeligneProduct k T) (oX : HomOrthogonal X) (oY : HomOrthogonal Y) :
    HomOrthogonal fun p : I × J => T.obj (X p.1, Y p.2) := by
  intro p q hpq
  have key : ∀ φ : T.obj (X p.1, Y p.2) ⟶ T.obj (X q.1, Y q.2), φ = 0 := by
    intro φ
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact h.eq_zero_of_right (oY.eq_zero h2) φ
    · exact h.eq_zero_of_left (oX.eq_zero h1) φ
  exact ⟨fun f g => by rw [key f, key g]⟩

/-- If every object of `C` is a finite direct sum of members of the family `X`, and every
object of `D` one of members of `Y`, both families being Hom-orthogonal with scalar
endomorphisms, then every object of the Deligne product is a finite direct sum of objects
`T (X i, Y j)`. -/
theorem nonempty_decomposition (h : IsDeligneProduct k T) (oX : HomOrthogonal X)
    (oY : HomOrthogonal Y) (hX : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hY : ∀ j (g : Y j ⟶ Y j), ∃ c : k, g = c • 𝟙 (Y j))
    (dX : ∀ A : C, Nonempty (Decomposition X A)) (dY : ∀ B : D, Nonempty (Decomposition Y B))
    (Z : E) : Nonempty (Decomposition (fun p : I × J => T.obj (X p.1, Y p.2)) Z) := by
  obtain ⟨n, A, B, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
  let DA := fun i => (dX (A i)).some
  let DB := fun i => (dY (B i)).some
  refine Decomposition.nonempty_of_sum_comp_eq_id (h.homOrthogonal oX oY)
    (fun p => h.exists_eq_smul_id (hX p.1) (hY p.2))
    (T := Σ i : Fin n, Fin (DA i).n × Fin (DB i).n)
    (fun t => ((DA t.1).idx t.2.1, (DB t.1).idx t.2.2))
    (fun t => e.inv ≫ b.π t.1 ≫ T.map (Prod.mkHom ((DA t.1).π t.2.1) ((DB t.1).π t.2.2)))
    (fun t => T.map (Prod.mkHom ((DA t.1).ι t.2.1) ((DB t.1).ι t.2.2)) ≫ b.ι t.1 ≫ e.hom) ?_
  have key : ∀ i, ∑ t : Fin (DA i).n × Fin (DB i).n,
      (e.inv ≫ b.π i ≫ T.map (Prod.mkHom ((DA i).π t.1) ((DB i).π t.2))) ≫
        T.map (Prod.mkHom ((DA i).ι t.1) ((DB i).ι t.2)) ≫ b.ι i ≫ e.hom =
      e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom := by
    intro i
    have h1 := h.map_sum_sum (T := T) Finset.univ Finset.univ
      (fun j => (DA i).π j ≫ (DA i).ι j) (fun l => (DB i).π l ≫ (DB i).ι l)
    rw [(DA i).total, (DB i).total] at h1
    replace h1 := (T.map_id (A i, B i)).symm.trans h1
    rw [Fintype.sum_prod_type]
    calc _ = e.inv ≫ b.π i ≫ (∑ j, ∑ l, T.map (Prod.mkHom ((DA i).π j ≫ (DA i).ι j)
          ((DB i).π l ≫ (DB i).ι l))) ≫ b.ι i ≫ e.hom := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [← T.map_comp_assoc]
          rfl
      _ = _ := by rw [← h1, Category.id_comp, Category.assoc]
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun i _ => key i, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]

end IsDeligneProduct

end Bilinear

section ProdPairing

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]

/-- The componentwise exact pairing in a product of monoidal categories. -/
@[reducible]
def prodExactPairing (X X' : C) (Y Y' : D) [ExactPairing X X'] [ExactPairing Y Y'] :
    ExactPairing (C := C × D) (X, Y) (X', Y') where
  coevaluation' := Prod.mkHom (η_ X X') (η_ Y Y')
  evaluation' := Prod.mkHom (ε_ X X') (ε_ Y Y')
  coevaluation_evaluation' :=
    Prod.ext (ExactPairing.coevaluation_evaluation X X') (ExactPairing.coevaluation_evaluation Y Y')
  evaluation_coevaluation' :=
    Prod.ext (ExactPairing.evaluation_coevaluation X X') (ExactPairing.evaluation_coevaluation Y Y')

end ProdPairing

end CatLib.TensorCategory
