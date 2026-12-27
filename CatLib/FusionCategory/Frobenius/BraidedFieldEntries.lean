/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:13:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidedFieldOrbit
public import CatLib.FusionCategory.Frobenius.BraidedFieldChange
public import CatLib.FusionCategory.Finiteness.Braidings
public import CatLib.FusionCategory.Finiteness.FieldBraiding

/-! # Algebraic entries of the braiding in the tensor frames

Conjugate a tensor form by each automorphism over its number field.
Pulling the braiding back to the fixed scalar extension gives
only finitely many possibilities, since this is a fusion category.
Matrix entries between simple summands therefore have finite orbits.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidedField
open CategoryTheory MonoidalCategory LinearTensorProduct Semisimple
open Functor.Monoidal
open scoped TensorProduct ScalarExtension Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {K : IntermediateField ℚ k} {B C : Type (u+1)}
    [Category.{u} C] [BraidedFusionCategory k C]

section
variable [Category.{u} B] [FusionCategory K B]
    {J : B ⥤ C} [J.Monoidal] (h : IsScalarExtension K J)
local notation "D" => ScalarExtension K k B
local notation "L" => ScalarExtension.of K k B

include h in
/-- A coefficient obtained by closing both sides of a crossing
with morphisms of the split form has finite Galois orbit. -/
theorem finite_entry {I : Type u} [Finite I] (d : SchurGenerators K I B) (X Y U : B)
    (f : U ⟶ X ⊗ Y) (g : Y ⊗ X ⟶ U) (s : k) (hn : 𝟙 (J.obj U) ≠ 0)
    (hs : J.map f ≫ (μIso J X Y).inv ≫ (β_ (J.obj X) (J.obj Y)).hom ≫
      (μIso J Y X).hom ≫ J.map g = s • 𝟙 (J.obj U)) :
    IsAlgebraic K s := by
  let : Finite (BraidedCategory D) := by
    let := ScalarExtension.fusion k d
    exact finite_braidings k _
  let w (b : BraidedCategory D) : (L).obj U ⟶ (L).obj U :=
    (L).map f ≫ (@BraidedCategory.braiding D _ _ b ((L).obj X) ((L).obj Y)).hom ≫ (L).map g
  let P (z : k) : (L).obj U ⟶ (L).obj U := z ⊗ₜ[K] (𝟙 U)
  have inj : Function.Injective P := by
    intro x y e
    have eq := congrArg ((conjugate h (AlgEquiv.refl : k ≃ₐ[K] k)).map) e
    change twistHom h (AlgEquiv.refl : k ≃ₐ[K] k) _ _ (x ⊗ₜ[K] (𝟙 U)) = twistHom h (AlgEquiv.refl : k ≃ₐ[K] k) _ _ (y ⊗ₜ[K] (𝟙 U)) at eq
    rw [twistHom_tmul,twistHom_tmul,J.map_id] at eq
    exact smul_left_injective k hn eq
  apply ColoredBraid.algebraic_of_finite_conjugates
  apply Set.Finite.of_finite_image (f := P) _ inj.injOn
  apply (Set.finite_range w).subset
  rintro _ ⟨_,⟨σ,rfl⟩,rfl⟩
  let T := conjugate h σ.symm
  let b := BraidedCategory.ofFullyFaithful T
  refine ⟨b, T.map_injective ?_⟩
  have hb : T.map (@BraidedCategory.braiding D _ _ b ((L).obj X) ((L).obj Y)).hom =
      (μIso J X Y).inv ≫ (β_ (J.obj X) (J.obj Y)).hom ≫ (μIso J Y X).hom := by
    change T.map (T.preimage _) = _
    rw [T.map_preimage]
    rfl
  unfold w
  rw [T.map_comp,T.map_comp,hb]
  change twistHom h σ.symm _ _ (1 ⊗ₜ[K] f) ≫ _ ≫ twistHom h σ.symm _ _ (1 ⊗ₜ[K] g) =
    twistHom h σ.symm _ _ (σ s ⊗ₜ[K] 𝟙 U)
  rw [twistHom_tmul,twistHom_tmul,twistHom_tmul,map_one,one_smul,one_smul,
    AlgEquiv.symm_apply_apply,J.map_id,Category.assoc,Category.assoc]
  exact hs

end

variable {P : AlgebraicTensorCoordinates k C} [NumberField K]
    (h : P.DefinedOver K)

/-- Matrix coefficient of an arbitrary crossing between two framed objects. -/
theorem crossing_scalar (X Y : Framed K C) (i j : SimpleClass C)
    (f : Framed.simple K C i ⟶ h.tensor X Y)
    (g : h.tensor Y X ⟶ Framed.simple K C j) :
    AlgScalar k (show i.rep ⟶ j.rep from f.val ≫ (β_ X.obj Y.obj).hom ≫ g.val) := by
  by_cases hz : (show i.rep ⟶ j.rep from f.val ≫ (β_ X.obj Y.obj).hom ≫ g.val) = 0
  · exact Or.inl hz
  have e : i = j := by
    let v : i.rep ⟶ j.rep := f.val ≫ (β_ X.obj Y.obj).hom ≫ g.val
    let := isIso_of_hom_simple (show v ≠ 0 from hz)
    simpa using SimpleClass.of_eq_iff.mpr ⟨asIso v⟩
  subst j
  let v : i.rep ⟶ i.rep := f.val ≫ (β_ X.obj Y.obj).hom ≫ g.val
  obtain ⟨z,hz⟩ := (split_of_isAlgClosed C k i.rep).2 (End.of v)
  have eq : v = z • 𝟙 i.rep := congrArg End.asHom hz.symm
  refine Or.inr ⟨rfl,z,mem_algebraicClosure_iff.mpr ?_,eq⟩
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := h.fusion
  let := h.forgetMonoidal
  let e := (equivShrink.{u} (SimpleClass C)).symm
  let d := Framed.reindex (Framed.generators K C) e
  let : Finite (Shrink.{u} (SimpleClass C)) := Finite.of_equiv _ e.symm
  have hz' := finite_entry (Framed.scalarExtension K C) d X Y (Framed.simple K C i) f g z
    (id_nonzero i.rep) (by
      change f.val ≫ 𝟙 _ ≫ (β_ X.obj Y.obj).hom ≫ 𝟙 _ ≫ g.val = _
      rw [Category.id_comp, Category.id_comp]
      exact eq)
  exact hz'.restrictScalars ℚ

/-- Algebraic entries, before choosing a single field for all pairs. -/
theorem crossing_defined (X Y : Framed K C) :
    (h.tensor X Y).frame.Defined (h.tensor Y X).frame (β_ X.obj Y.obj).hom := by
  intro i j
  exact crossing_scalar h X Y _ _ ⟨_,(h.tensor X Y).rational.inclusion i⟩
    ⟨_,(h.tensor Y X).rational.projection j⟩

end CatLib.Frobenius.BraidedField
