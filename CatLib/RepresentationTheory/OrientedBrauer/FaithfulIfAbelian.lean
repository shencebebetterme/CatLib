/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:14:38 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.ProbeKernel
public import CatLib.CategoryTheory.Monoidal.KaroubiRigidity

/-! # A nonfaithful specialization obstructs abelianness

An additive tensor functor need not carry kernels to kernels. Here
kernels in the source would suffice. Rigidity turns a morphism in
the kernel of the functor into a functional. Each composite with
a map from the unit is scalar and must vanish, so the kernel
obstruction forces the functional itself to be zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits AdditiveEnvelope Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] [CharZero k] {t : k} {σ : Option k}
    {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    [MonoidalPreadditive D]

local notation "I" => inclusion (Word t σ)

omit [CharZero k] [MonoidalPreadditive D] in
theorem faithful_on_unit (s : Standard σ) (F : Completed t σ ⥤ D)
    [F.Additive] [F.Linear k] [F.Monoidal] (nz : ¬ IsZero (𝟙_ D))
    (u : ((I).obj (𝟙_ _)) ⟶ ((I).obj (𝟙_ _))) (hu : F.map u = 0) : u = 0 := by
  have e : 𝟙_ D ≅ F.obj ((I).obj (𝟙_ _)) := εIso F ≪≫ F.mapIso (εIso (I))
  have v : 𝟙 (F.obj ((I).obj (𝟙_ _))) ≠ 0 := by
    intro h
    exact nz ((IsZero.iff_id_eq_zero _).mpr h |>.of_iso e)
  have z : 𝟙 ((I).obj (𝟙_ _)) ≠ 0 := fun p => v (by rw [← F.map_id, p, F.map_zero])
  have rank : Module.finrank k (((I).obj (𝟙_ _)) ⟶ ((I).obj (𝟙_ _))) = 1 :=
    (inclusionEquiv (𝟙_ (Word t σ)) (𝟙_ _)).finrank_eq.symm.trans (finrank_unit t s)
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 ((I).obj (𝟙_ _))) z).mp rank u
  rw [F.map_smul, F.map_id, smul_eq_zero] at hu
  rw [hu.resolve_right v, zero_smul]

omit [MonoidalPreadditive D] in
theorem faithful_functional (s : Standard σ) (F : Completed t σ ⥤ D)
    [F.Additive] [F.Linear k] [F.Monoidal] (nz : ¬ IsZero (𝟙_ D))
    [HasKernels (Completed t σ)] {X : Completed t σ}
    (g : X ⟶ 𝟙_ (Completed t σ)) (hg : F.map g = 0) : g = 0 := by
  apply (cancel_mono (εIso (I)).hom).mp
  rw [zero_comp]
  apply functional_eq_zero s
  intro a
  exact faithful_on_unit s F nz _ (by rw [Functor.map_comp,Functor.map_comp,hg,zero_comp,comp_zero])

/-- In the presence of kernels, all linear tensor functors to a nonzero
target would be faithful, without an assumption of exactness. -/
theorem faithful_of_kernels (s : Standard σ) (F : Completed t σ ⥤ D)
    [F.Additive] [F.Linear k] [F.Monoidal] (nz : ¬ IsZero (𝟙_ D))
    [HasKernels (Completed t σ)] : F.Faithful where
  map_injective := by
    intro X Y a b e
    let f := a - b
    have hf : F.map f = 0 := by rw [show f = a - b from rfl,F.map_sub,e,sub_self]
    let L := (tensorLeftHomLinearEquiv k X Y (Yᘁ) (𝟙_ _)).symm
    have q : F.map (L (f ≫ (ρ_ Y).inv)) = 0 := by
      change F.map (Yᘁ ◁ (f ≫ (ρ_ Y).inv) ≫ (α_ _ _ _).inv ≫
        (ε_ Y (Yᘁ)) ▷ (𝟙_ _) ≫ (λ_ _).hom) = 0
      rw [F.map_comp, Functor.Monoidal.map_whiskerLeft,F.map_comp,hf,zero_comp,
        MonoidalPreadditive.whiskerLeft_zero,zero_comp,comp_zero,zero_comp]
    have z := faithful_functional s F nz _ q
    apply sub_eq_zero.mp
    apply (cancel_mono (ρ_ Y).inv).mp
    rw [zero_comp]
    exact L.injective (z.trans (map_zero L).symm)

/-- In particular, a single nonfaithful specialization suffices. -/
theorem not_abelian_of_specialization (s : Standard σ) (F : Completed t σ ⥤ D)
    [F.Additive] [F.Linear k] [F.Monoidal] (nz : ¬ IsZero (𝟙_ D)) (h : ¬ F.Faithful) :
    ¬ Nonempty (Abelian (Completed t σ)) := by
  rintro ⟨a⟩
  exact h (faithful_of_kernels s F nz)

end CatLib.OrientedBrauer
