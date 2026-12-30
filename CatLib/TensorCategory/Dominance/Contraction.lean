/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:42:53 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.Support
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # A contracting tensor factor from dominance

Split a projective generator off an image and cover its complement by a
fixed number of copies of the generator. The resulting estimate survives
every additive functor preserving epimorphisms, in particular tensoring
on both sides by arbitrary objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveLifting
open CategoryTheory Category Limits MonoidalCategory Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Projective objects are summands of actual images under a dominant
functor, because they are also injective in the rigid target. -/
theorem _root_.CatLib.IsDominant.projective_retract {C D : Type*} [Category* C] [Category* D]
    [Abelian D] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D]
    {F : C ⥤ D} (dom : IsDominant F) (P : D) [Projective P] :
    ∃ X : C, Nonempty (Retract P (F.obj X)) := by
  obtain ⟨X, S, i, p, hi, he⟩ := dom P
  let j := (sectionOfEpi p).i ≫ i
  have : Mono j := by unfold j; infer_instance
  have := injective_of_projective P
  exact ⟨X, ⟨⟨j, Injective.factorThru (𝟙 P) j, Injective.comp_factorThru ..⟩⟩⟩

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D] (F : C ⥤ D)

theorem generator_summand (dom : IsDominant F) :
    ∃ (G : C) (E T : D), Nonempty (Retract (𝟙_ C) G) ∧
      Projective E ∧ IsSeparator E ∧ Nonempty (F.obj G ≅ E ⊞ T) := by
  obtain ⟨E,hp,hs⟩ := FiniteAbelianCategory.exists_projective_separator (C := D) k
  obtain ⟨U,⟨a⟩⟩ := dom.projective_retract E
  let G := U ⊞ 𝟙_ C
  let r : Retract U G := ⟨biprod.inl,biprod.fst,by simp⟩
  let j := a.i ≫ (r.map F).i
  have hj : Mono j := by unfold j; infer_instance
  have h := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact j)
    hj (inferInstanceAs (Epi (cokernel.π j)))
  have : Injective (ShortComplex.cokernelSequence j).X₁ := injective_of_projective E
  exact ⟨G,E,cokernel j,⟨⟨biprod.inr,biprod.snd,by simp⟩⟩,hp,hs,
    ⟨h.splittingOfInjective.isoBinaryBiproduct⟩⟩

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

theorem contraction {E T H : D} (s : H ≅ E ⊞ T) (hs : IsSeparator E) (Y : D)
    (B : D ⥤ D) [B.Additive] [B.PreservesEpimorphisms] :
    (Module.finrank k (E ⟶ T) + 1) * size k Y (B.obj T) ≤
      Module.finrank k (E ⟶ T) * size k Y (B.obj H) := by
  let m := Module.finrank k (E ⟶ T)
  let V := fun _ : Fin m => E
  let p : (⨁ V) ⟶ T := biproduct.desc (Module.finBasis k (E ⟶ T))
  have : Epi p := FiniteRightAdjoint.epi_basisDesc k E T hs
  have le := size_epi k Y (B.map p)
  rw [size_iso k Y (B.mapBiproduct V),size_biproduct] at le
  have h : size k Y (B.obj T) ≤ m * size k Y (B.obj E) := by simpa [V] using le
  rw [size_iso k Y (B.mapIso s ≪≫ B.mapBiprod E T),size_sum,
    Nat.succ_mul,Nat.mul_add,Nat.add_comm]
  exact Nat.add_le_add_right h _

theorem contract_tensor {E T H : D} (s : H ≅ E ⊞ T) (hs : IsSeparator E) (Y X Z : D) :
    (Module.finrank k (E ⟶ T) + 1) * size k Y (X ⊗ T ⊗ Z) ≤
      Module.finrank k (E ⟶ T) * size k Y (X ⊗ H ⊗ Z) := by
  let := (tensorRightAdjunction Z Zᘁ).isLeftAdjoint
  let := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint
  exact contraction k s hs Y (tensorRight Z ⋙ tensorLeft X)

end CatLib.ProjectiveLifting
