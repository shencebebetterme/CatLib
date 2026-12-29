/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:25:47 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.BraidedRecovery
public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.Models.FiniteGroupRepresentations.BraidedRestriction

/-! # De-equivariantization by a transparent Tannakian category

Recognition of the group, for example by prime order, permits a prescribed group in the representation functor.
The result retains both the actual braided quotient functor and the
comparison with the equivariantization of its target.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory ClosedSimpleClasses FiniteGroupRepresentations
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

universe w v u
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (G : Type w) [Group G] [Fintype G] (prime : (Nat.card G).Prime)
    (S : ClosedSimpleClasses k C) (central : S ≤ centralizerClasses k (⊤ : ObjectProperty C))
    (tan : S.Tannakian) (mass : S.fpDim = Nat.card G)

omit [Fintype G] in
/-- The finite group reconstructed from the symmetric subcategory is
isomorphic to the chosen group. The dimension fixes its order. -/
def Recognizes : Prop :=
  ∀ (L : Type w) [Group L] [Finite L], Nat.card L = Nat.card G →
    LinearBraidedEquivalence k S.Category (FDRep k L) → Nonempty (L ≃* G)

variable (recog : Recognizes G S)
include central tan mass recog

omit [Fintype G] in
/-- Realize a transparent Tannakian subcategory as a central representation embedding. -/
theorem embedding_of_recognition :
    ∃ (F : FDRep k G ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
      (_ : F.Full) (_ : F.Faithful), (∀ V X, Centralizes X (F.obj V)) ∧
        F.essImage = S.property := by
  let := S.inheritedSymmetry tan.1
  obtain ⟨L,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k S.Category).mp
    ((S.tannakian_iff tan.1).mp tan)
  let : NeZero (Nat.card L : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k L
  have card : Nat.card L = Nat.card G := by
    have eq := (fusionGlobalFPDim_equivalence k E.equiv).trans
      (FiniteGroupRepresentations.globalFPDim k L)
    exact_mod_cast eq.symm.trans mass
  obtain ⟨f⟩ := recog L card E
  let J := (braidedRestriction k f).trans E.symm
  let F := J.equiv.functor ⋙ S.property.ι
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · intro V X
    have c := (property_le_iff ..).mpr central (F.obj V) (J.equiv.functor.obj V).property
    rw [centralizerClasses_property] at c
    exact (c X trivial).symm
  · apply le_antisymm
    · rintro X ⟨V,⟨i⟩⟩
      exact S.property.prop_of_iso i (J.equiv.functor.obj V).property
    · intro X hx
      let W : S.Category := ⟨X,hx⟩
      exact ⟨J.equiv.inverse.obj W,⟨S.property.ι.mapIso (J.equiv.counitIso.app W)⟩⟩

/-- Quotient by the regular function algebra. This does not assume that the
chosen subcategory exhausts the Müger center. -/
theorem quotient_of_recognition :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : BraidedFusionCategory k D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear k) (_ : J.Faithful),
      IsDominant J ∧ Recovered k G J ∧
      (∀ X, S.property X → IsSumOfTensorUnits (J.obj X)) ∧
      fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k / Nat.card G := by
  obtain ⟨F,b,a,l,f,i,c,t⟩ := embedding_of_recognition G S central tan mass recog
  let := braidedFusion F c
  let J := (rightModuleMonad (algebra F).X).free
  let : J.Braided := quotientBraided F c
  let := faithful_of_fusionTensorFunctor k J
  refine ⟨Modules F,inferInstance,inferInstance,J,inferInstance,inferInstance,?_,
    inferInstance,dominant_free F,recovered F c,?_,dim_modules F c⟩
  · exact ⟨fun f r => Monad.Algebra.Hom.ext (MonoidalLinear.smul_whiskerRight r f (algebra F).X)⟩
  · rw [← t]
    rintro X ⟨V,⟨e⟩⟩
    exact (free_isSumOfTensorUnits F V).iso (J.mapIso e)

omit recog
include prime

omit [Fintype G] [IsAlgClosed k] [CharZero k] [Fintype (SimpleClass C)] central tan mass in
theorem recognizes_prime : Recognizes G S := by
  intro L group finite card E
  let : Fact (Nat.card G).Prime := ⟨prime⟩
  exact ⟨mulEquivOfPrimeCardEq card rfl⟩

omit [Fintype G] in
/-- Realize a transparent Tannakian subcategory as a central representation embedding. -/
theorem prime_embedding :
    ∃ (F : FDRep k G ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
      (_ : F.Full) (_ : F.Faithful), (∀ V X, Centralizes X (F.obj V)) ∧
        F.essImage = S.property :=
  embedding_of_recognition G S central tan mass (recognizes_prime G prime S)

/-- Quotient by the regular function algebra. This does not assume that the
chosen subcategory exhausts the Müger center. -/
theorem prime_quotient :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : BraidedFusionCategory k D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear k) (_ : J.Faithful),
      IsDominant J ∧ Recovered k G J ∧
      (∀ X, S.property X → IsSumOfTensorUnits (J.obj X)) ∧
      fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k / Nat.card G :=
  quotient_of_recognition G S central tan mass (recognizes_prime G prime S)

end CatLib.Deequivariantization
