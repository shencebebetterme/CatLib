/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:38:31 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Vafa.QuasiUnipotent
public import CatLib.CategoryTheory.Monoidal.Centralizer.PeriodReverse

/-! # Uniform nilpotence and the least quasi-period of the braiding -/

@[expose] public section
noncomputable section
namespace CatLib.BraidingPeriod
open CategoryTheory Limits MonoidalCategory Vafa
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

theorem tensor_ext {P X Y Z : C} (sep : IsSeparator P) {a b : X ⊗ Y ⟶ Z}
    (e : ∀ (f : P ⟶ X) (g : P ⟶ Y), (f ⊗ₘ g) ≫ a = (f ⊗ₘ g) ≫ b) : a = b := by
  apply (tensorRightHomEquiv X Y (Yᘁ : C) Z).injective
  apply sep.def
  intro f
  apply (tensorRightHomEquiv P Y (Yᘁ : C) Z).symm.injective
  rw [tensorRightHomEquiv_symm_naturality,tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  apply (tensorLeftHomEquiv Y (ᘁP : C) P Z).injective
  apply sep.def
  intro g
  apply (tensorLeftHomEquiv P (ᘁP : C) P Z).symm.injective
  rw [tensorLeftHomEquiv_symm_naturality,tensorLeftHomEquiv_symm_naturality,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply,← Category.assoc,← Category.assoc,
    whisker_exchange,← tensorHom_def]
  exact e f g

omit [MonoidalCategory C] [RigidCategory C] in
theorem power_intertwine {X Y : C} {u : End X} {v : End Y} {f : X ⟶ Y}
    (e : u.asHom ≫ f = f ≫ v.asHom) (n : ℕ) :
    (u^n).asHom ≫ f = f ≫ (v^n).asHom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,End.mul_asHom,End.mul_asHom,Category.assoc,ih,
      ← Category.assoc,e,Category.assoc]

variable [Preadditive C] [BraidedCategory C]

/-- One generator pair suffices for a common nilpotence index. -/
theorem of_separator {P : C} (sep : IsSeparator P) {n m : ℕ}
    (h : (crossing P P ^ n - 1)^m = 0) : Holds C n m := by
  intro X Y
  apply End.ext
  apply tensor_ext sep
  intro f g
  have e : (crossing P P).asHom ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ (crossing X Y).asHom := by
    change (doubleBraiding P P).inv ≫ _ = _ ≫ (doubleBraiding X Y).inv
    simp [doubleBraiding]
  have t : (crossing P P ^ n - 1).asHom ≫ (f ⊗ₘ g) =
      (f ⊗ₘ g) ≫ (crossing X Y ^ n - 1).asHom := by
    rw [End.sub_asHom,End.sub_asHom,End.one_asHom,End.one_asHom,Preadditive.sub_comp,
      Preadditive.comp_sub,Category.id_comp,Category.comp_id,power_intertwine e]
  rw [← power_intertwine t,h]
  simp

theorem uniform_iff {P : C} (sep : IsSeparator P) (n : ℕ) :
    (∃ m, Holds C n m) ↔ ∀ X Y : C, IsNilpotent (monodromyEnd X Y ^ n - 1) := by
  constructor
  · rintro ⟨m,h⟩ X Y
    exact ⟨m,(reverse_iff n m).mp h X Y⟩
  · intro h
    obtain ⟨m,e⟩ := h P P
    exact ⟨m,(reverse_iff n m).mpr
      (@of_separator C _ _ _ _ (reverseBraiding C) P sep n m e)⟩

/-- The least positive power making the monodromy unipotent. -/
def leastPeriod (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C]
    [BraidedCategory C] : ℕ := sInf {n : ℕ | 0 < n ∧ ∃ m, Holds C n m}

omit [RigidCategory C] in
theorem leastPeriod_reverse :
    leastPeriod C = (letI := reverseBraiding C; leastPeriod C) := by
  unfold leastPeriod
  congr 1
  ext n
  exact and_congr_right fun _ => exists_congr fun m => reverse_iff n m

omit [RigidCategory C] in
theorem leastPeriod_braided {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
    [BraidedCategory D] [HasBinaryProducts C] [HasBinaryProducts D]
    (F : C ⥤ D) [F.Braided] [F.IsEquivalence] : leastPeriod C = leastPeriod D := by
  unfold leastPeriod
  congr 1
  ext n
  exact and_congr_right fun _ => exists_congr fun m => braided_iff F n m

end

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
    [Linear k C] [MonoidalLinear k C] [FiniteAbelianCategory k C]

include k in
theorem leastPeriod_spec :
    IsLeast {n : ℕ | 0 < n ∧ ∀ X Y : C, IsNilpotent (monodromyEnd X Y ^ n - 1)}
      (leastPeriod C) := by
  obtain ⟨P,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  let s := {n : ℕ | 0 < n ∧ ∃ m, Holds C n m}
  have e : {n : ℕ | 0 < n ∧ ∀ X Y : C, IsNilpotent (monodromyEnd X Y ^ n - 1)} = s := by
    ext n
    exact and_congr_right fun _ => (uniform_iff sep n).symm
  rw [e]
  refine ⟨Nat.sInf_mem ?_,fun _ h => Nat.sInf_le h⟩
  let := FiniteAbelianCategory.finite_simples (C := C) k
  obtain ⟨n,p,_,h⟩ := Vafa.quasi_unipotent (C := C) k
  exact ⟨2*n,by omega,(uniform_iff sep _).mpr h⟩

end CatLib.BraidingPeriod
