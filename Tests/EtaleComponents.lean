/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:26:16 +08:00
-/
import CatLib.FusionCategory.EtaleComponents

/-! # Maps out of arbitrary finite étale decompositions -/

open CatLib CatLib.AlgebraBlock CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]

example [IsAlgClosed k] (a : IsEtaleAlgebraObject A) (D : Mon C)
    (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1) :
    ∃ (V : Fin (Module.finrank k (𝟙_ C ⟶ A)) → C) (_ : ∀ i, MonObj (V i))
      (e : A ≅ ⨁ V), (∀ i, IsConnectedEtaleAlgebraObject k (V i)) ∧
      ∀ f : Mon.mk A ⟶ D, ∃! u : Σ i, Mon.mk (V i) ⟶ D,
        (e.hom ≫ biproduct.π V u.1) ≫ u.2.hom = f.hom := by
  obtain ⟨V, m, e, h⟩ := a.connected_components k
  let q := biproductHomEquiv e (fun i => (h i).2) d
  refine ⟨V, m, e, fun i => (h i).1, fun f =>
    ⟨q.symm f, congrArg Mon.Hom.hom (q.apply_symm_apply f), ?_⟩⟩
  intro u hu
  exact q.injective ((Mon.Hom.ext hu).trans (q.apply_symm_apply f).symm)

example {V W : Fin 2 → C} [∀ i, MonObj (V i)] [∀ i, MonObj (W i)]
    (e : A ≅ ⨁ V) (f : A ≅ ⨁ W)
    (h : ∀ i, IsConnectedEtaleAlgebraObject k (V i) ∧ IsMonHom (e.hom ≫ biproduct.π V i))
    (r : ∀ i, IsConnectedEtaleAlgebraObject k (W i) ∧ IsMonHom (f.hom ≫ biproduct.π W i)) :
    Module.finrank k (𝟙_ C ⟶ A) = 2 ∧
    ∃ σ : Equiv.Perm (Fin 2), ∀ i, Nonempty (Mon.mk (V i) ≅ Mon.mk (W (σ i))) := by
  obtain ⟨σ, t⟩ := connected_decomposition_unique e f h r
  refine ⟨(card_factors e (fun i => (h i).1.2)).symm.trans (Fintype.card_fin _), σ, fun i => ?_⟩
  obtain ⟨u, hu, _⟩ := t i
  exact ⟨Mon.mkIso' u⟩

example [IsAlgClosed k] (a : IsEtaleAlgebraObject A) (h : IsCompletelyAnisotropic k C) :
    IsSumOfTensorUnits A :=
  h.isSumOfTensorUnits a
