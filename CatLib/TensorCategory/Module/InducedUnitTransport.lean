/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:38:33 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterComparison
public import CatLib.FusionCategory.Witt.CentralFunctor
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Transport of the induced unit algebra -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Category MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {C B D : Type*} [Category* C] [Category* B] [Category* D]
    [MonoidalCategory C] [MonoidalCategory B] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {I : D ⥤ C} (a : F ⊣ I)

/-- Recognize the induced algebra by a universal arrow compatible with
multiplication. The unit is forced by invertibility. -/
theorem induced_of_universal_fac (A : Mon C) (p : F.obj A.X ⟶ 𝟙_ D)
    (h : ∀ T : C, Function.Bijective (fun g : T ⟶ A.X => F.map g ≫ p))
    (m : Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X] ≫ p =
      (p ⊗ₘ p) ≫ (λ_ (𝟙_ D)).hom) :
    ∃ i : A ≅ inducedUnitAlgebra a, F.map i.hom.hom ≫ a.counit.app (𝟙_ D) = p := by
  let t := a.homEquiv _ _ p
  let q := a.counit.app (𝟙_ D)
  have eq : F.map t ≫ q = p := (a.homEquiv _ _).symm_apply_apply p
  have iso : IsIso t := by
    apply isIso_of_map_comp_bijective (𝟭 C)
    intro T
    have w : (fun g : T ⟶ A.X => (𝟭 C).map g ≫ t) =
        (fun g => a.homEquiv T (𝟙_ D) (F.map g ≫ p)) := by
      funext g
      apply (a.homEquiv _ _).symm.injective
      erw [Equiv.symm_apply_apply]
      change F.map (g ≫ t) ≫ q = _
      rw [F.map_comp,assoc,eq]
    rw [w]
    exact (a.homEquiv _ _).bijective.comp (h T)
  let B := inducedUnitAlgebra a
  have l : μ[A.X] ≫ t = (t ⊗ₘ t) ≫ μ[B.X] := by
    apply (a.homEquiv _ _).symm.injective
    apply (cancel_epi (Functor.LaxMonoidal.μ F A.X A.X)).mp
    change _ ≫ F.map (μ[A.X] ≫ t) ≫ q = _ ≫ F.map ((t ⊗ₘ t) ≫ μ[B.X]) ≫ q
    rw [F.map_comp,assoc,eq,m,F.map_comp,assoc,← μ_natural_assoc]
    erw [inducedUnit_mul_counit a,tensorHom_comp_tensorHom_assoc,eq]
  let : IsMonHom (M := A.X) (N := B.X) (asIso t).hom :=
    isMonHom_of_iso_mul (A := A.X) (B := B.X) (asIso t) l
  exact ⟨Mon.mkIso' (M := A.X) (N := B.X) (asIso t),eq⟩

theorem induced_of_universal (A : Mon C) (p : F.obj A.X ⟶ 𝟙_ D)
    (h : ∀ T : C, Function.Bijective (fun g : T ⟶ A.X => F.map g ≫ p))
    (m : Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X] ≫ p =
      (p ⊗ₘ p) ≫ (λ_ (𝟙_ D)).hom) :
    Nonempty (A ≅ inducedUnitAlgebra a) := by
  obtain ⟨i,_⟩ := induced_of_universal_fac a A p h m
  exact ⟨i⟩

variable {G : C ⥤ B} [G.Monoidal] {R : B ⥤ C} (b : G ⊣ R)
    (K : B ⥤ D) [K.Monoidal] [K.Full] [K.Faithful]

/-- A fully faithful change of target in a tensor square leaves the
algebra induced from the unit unchanged. -/
theorem induced_of_square_fac (w : F ≅ G ⋙ K) [w.hom.IsMonoidal] :
    ∃ i : inducedUnitAlgebra b ≅ inducedUnitAlgebra a,
      F.map i.hom.hom ≫ a.counit.app (𝟙_ D) =
        w.hom.app (inducedUnitAlgebra b).X ≫ K.map (b.counit.app (𝟙_ B)) ≫ Functor.OplaxMonoidal.η K := by
  let A := inducedUnitAlgebra b
  let q := b.counit.app (𝟙_ B)
  let p := w.hom.app A.X ≫ K.map q ≫ Functor.OplaxMonoidal.η K
  apply induced_of_universal_fac a A p
  · intro T
    let e := (b.homEquiv T (𝟙_ B)).symm.trans <|
      (Functor.FullyFaithful.ofFullyFaithful K).homEquiv.trans <|
      (w.app T).symm.homCongr (Functor.Monoidal.εIso K).symm
    have eq : (fun g : T ⟶ A.X => F.map g ≫ p) = ⇑e := by
      funext g
      change F.map g ≫ w.hom.app A.X ≫ K.map q ≫ Functor.OplaxMonoidal.η K =
        w.hom.app T ≫ K.map (G.map g ≫ q) ≫ Functor.OplaxMonoidal.η K
      rw [← assoc,w.hom.naturality,assoc,K.map_comp,assoc]
      rfl
    rw [eq]
    exact e.bijective
  · have t : Functor.LaxMonoidal.μ K (𝟙_ B) (𝟙_ B) ≫ K.map (λ_ (𝟙_ B)).hom ≫ Functor.OplaxMonoidal.η K =
        (Functor.OplaxMonoidal.η K ⊗ₘ Functor.OplaxMonoidal.η K) ≫ (λ_ (𝟙_ D)).hom := by
      rw [← left_unitality_hom,assoc,Functor.Monoidal.μ_δ_assoc,
        MonoidalCategory.tensorHom_def,assoc,assoc,leftUnitor_naturality]
    dsimp only [p]
    rw [← assoc (F.map _),w.hom.naturality,assoc (w.hom.app _),NatTrans.IsMonoidal.tensor_assoc]
    simp only [comp_μ,Functor.comp_map,assoc]
    erw [← K.map_comp_assoc,← K.map_comp_assoc,assoc,inducedUnit_mul_counit b,K.map_comp,assoc,
      ← μ_natural_assoc,t, tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,assoc]

theorem induced_of_square (s : MonoidallyIsomorphic F (G ⋙ K)) :
    Nonempty (inducedUnitAlgebra b ≅ inducedUnitAlgebra a) := by
  obtain ⟨w,hw⟩ := s
  obtain ⟨i,_⟩ := induced_of_square_fac a b K w
  exact ⟨i⟩

end CatLib.TensorFunctor
