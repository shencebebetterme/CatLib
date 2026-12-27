/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:55:19 +08:00
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:43:32 +08:00
-/
module
public import CatLib.FusionCategory.Unitarity.Linear.CStarTensor.Properties
public import CatLib.TensorCategory.UnitaryEquivalence
public import CatLib.TensorCategory.Unitary.Functor

public import CatLib.CategoryTheory.Dagger.Polar.Model
public import CatLib.FusionCategory.Unitarity.Polar.Factorization

/-! # Polar decomposition for semisimple C*-tensor categories -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Limits Functor.Monoidal

section
variable {C D : Type*} [Category* C] [Category* D]

theorem unitaryEssSurj [Preadditive D] [Linear ℂ D] [CStarCategory D]
    (F : C ⥤ D) [F.EssSurj] : UnitaryEssSurj F :=
  fun Y => ⟨F.objPreimage Y,CStarCategory.phase (F.objObjPreimageIso Y),
    CStarCategory.phase_unitary _⟩

/-- For a C*-target the unitary comparison exists without local finiteness. -/
theorem IsUnitary.monoidalEquivalence [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    [Preadditive D] [Linear ℂ D] [CStarCategory D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
    (u : IsUnitary F) : TensorCategory.IsUnitaryMonoidalEquivalence F :=
  ⟨inferInstance, inferInstance, inferInstance, u, unitaryEssSurj F⟩

variable [Preadditive D] [Linear ℂ D] [CStarCategory D] [MonoidalCategory D]

/-- The positive tensorator on the identity functor also has a positive inverse. -/
theorem positiveRepresentative_iff (P : D ⥤ D) [P.Monoidal] :
    CatLib.TensorCategory.IsPositiveMonoidalAutoequivalence P ↔
      ∃ (M : (𝟭 D).Monoidal) (i : P ≅ 𝟭 D),
        (∀ X Y : D, Positive (@μIso D _ _ D _ _ (𝟭 D) M X Y).hom ∧
          Positive (@μIso D _ _ D _ _ (𝟭 D) M X Y).inv) ∧
        @NatTrans.IsMonoidal _ _ _ _ _ _ P (𝟭 D) i.hom _ M.toLaxMonoidal := by
  constructor
  · rintro ⟨M,h,i,t⟩
    refine ⟨M,i,fun X Y => ?_,t⟩
    have p : Positive (@μIso D _ _ D _ _ (𝟭 D) M X Y).hom := h X Y
    exact ⟨p,p.inv⟩
  · rintro ⟨M,i,h,t⟩
    exact ⟨M,fun X Y => (h X Y).1,i,t⟩

end

variable {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear ℂ C] [CStarCategory C]
    [Preadditive D] [Linear ℂ D] [CStarCategory D]

omit [CStarCategory C] in
theorem semisimple_of_sums [HasFiniteBiproducts C]
    (h : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C), (∀ i, ScalarEnd (S i)) ∧ Nonempty (X ≅ ⨁ S)) :
    SemisimpleDagger C := by
  intro X
  obtain ⟨n,S,k,⟨e⟩⟩ := h X
  refine ⟨n,S,k,⟨{
    proj := fun i => e.hom ≫ biproduct.π S i
    incl := fun i => biproduct.ι S i ≫ e.inv
    self := fun i => by simp
    other := fun {i j} t => by simp [biproduct.ι_π_ne _ t]
    total := ?_ }⟩⟩
  simp only [Category.assoc,← Preadditive.comp_sum]
  simp only [← Category.assoc (biproduct.π S _),← Preadditive.sum_comp,biproduct.total,
    id_comp,Iso.hom_inv_id]

/-- The simple biproducts give resolutions for the analytic polar decomposition. -/
theorem _root_.CatLib.TensorCategory.IsSemisimpleCStarCategory.semisimpleDagger
    (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    [DaggerLinear C] [CatLib.TensorCategory.IsSemisimpleCStarCategory C] :
    CStarCategory.SemisimpleDagger C := by
  let := CatLib.TensorCategory.IsSemisimpleCStarCategory.hasFiniteBiproducts (C := C)
  apply Unitary.semisimple_of_sums
  intro X
  obtain ⟨n,S,b,t,⟨hb⟩,⟨e⟩⟩ :=
    CatLib.TensorCategory.IsSemisimpleCStarCategory.exists_simples_biproduct X
  refine ⟨n,S,fun i f => ?_,⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
  obtain ⟨z,h⟩ := (t i).surjective (End.of f)
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact ⟨z,congrArg End.asHom h.symm⟩

theorem dagger_model_unique {F G : C ⥤ D} (H : PreservesDagger F) (K : PreservesDagger G)
    (i : F ≅ G) : ∃ e : F ≅ G, ∀ X, IsUnitaryIso (e.app X) :=
  ⟨naturalPhase H K i,fun X => phase_unitary (i.app X)⟩

variable [MonoidalCategory C] [UnitaryMonoidalCategory C]
  [MonoidalCategory D] [UnitaryMonoidalCategory D]
  (h : SemisimpleDagger C) (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
include h

/-- Reutter Corollary 2.4. Only the source has to be semisimple. -/
theorem semisimple_polar : HasPolarFactorization F := by
  obtain ⟨G,i,H⟩ := SemisimpleDagger.model F h
  exact categorified_polar F G i H

/-- Reutter's positive factor is represented on the identity functor. The
unitary factor reaches every target object by a unitary isomorphism. -/
theorem polar_representatives :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (P : D ⥤ D) (_ : P.Monoidal) (i : F ≅ G ⋙ P),
      TensorCategory.IsUnitaryMonoidalEquivalence G ∧
      TensorCategory.IsPositiveMonoidalAutoequivalence P ∧ NatTrans.IsMonoidal i.hom := by
  obtain ⟨G,m,P,i,e,u,hp,hi⟩ := semisimple_polar h F
  let j := i ≪≫ G.rightUnitor
  let := Functor.additive_of_iso j
  let := Functor.linear_of_iso ℂ j
  let M := P.toMonoidal
  refine ⟨G,m,𝟭 D,M,i,u.monoidalEquivalence,⟨M,fun X Y => (hp X Y).1,Iso.refl _,?_⟩,hi⟩
  exact @NatTrans.IsMonoidal.id D _ _ D _ _ (𝟭 D) M.toLaxMonoidal

/-- Uniqueness of unitary structure up to a unitary monoidal equivalence. -/
theorem semisimple_equivalence :
    ∃ (G : C ⥤ D) (_m : G.Monoidal), G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧
      IsUnitary G ∧ Nonempty (F ≅ G) := by
  obtain ⟨G,m,P,_,i,⟨a,l,e,u,_⟩,⟨_,_,j,_⟩,_⟩ := polar_representatives h F
  exact ⟨G,m,e,a,l,u,⟨i ≪≫ Functor.isoWhiskerLeft G j ≪≫ G.rightUnitor⟩⟩

end CatLib.Unitary
