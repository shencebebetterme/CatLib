/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:55:55 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.NormTransport
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Squared norms under a change of scalars

The monoidal functor only has to act by the specified field homomorphism
on scalar endomorphisms of the unit. In particular its maps on Hom spaces
need not be surjective.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000


open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k L : Type*} [Field k] [Field L]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory L D]
    (f : k →+* L) (F : C ⥤ D) [F.Monoidal]
    (hf : ∀ z : k, F.map (z • 𝟙 (𝟙_ C)) = f z • 𝟙 (F.obj (𝟙_ C)))

include hf in
theorem trace_map {X Y : C} [a : ExactPairing X Y] [b : ExactPairing Y X] :
    pairingTrace L (mapExactPairing F X Y) (mapExactPairing F Y X) = f (pairingTrace k a b) := by
  rw [pairingTrace_eq_iff]
  change (ε F ≫ F.map a.coevaluation' ≫ δ F X Y) ≫
    μ F X Y ≫ F.map b.evaluation' ≫ η F = _
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← Category.assoc (F.map _),
    ← F.map_comp, pairingTrace_asHom k, hf, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Functor.Monoidal.ε_η]

include hf in
theorem norm_map [IsAlgClosed k] [IsAlgClosed L] {X : C} [Simple X] {Y : D} [Simple Y]
    (u : Y ≅ F.obj X) : squaredNorm L Y = f (squaredNorm k X) := by
  let := AdmitsMultifusion.ofExisting k C
  let := AdmitsMultifusion.ofExisting L D
  obtain ⟨s⟩ := TensorCategory.nonempty_iso_rightDual_rightDual k X
  obtain ⟨t⟩ := TensorCategory.nonempty_iso_rightDual_rightDual L Y
  let b := reversePairing s
  rw [squaredNorm_eq_of_scalar k s, squaredNorm_eq_of_scalar L t, ← pairingNorm_reverse k s,
    ← pairingNorm_eq_of_iso L (mapExactPairing F X (Xᘁ)) (mapExactPairing F (Xᘁ) X) u t]
  unfold pairingNorm
  rw [trace_map f F hf, trace_map f F hf, map_mul]

include hf in
theorem monoidal_iff [IsAlgClosed k] [IsAlgClosed L] (e : SimpleClass C ≃ SimpleClass D)
    (he : ∀ i, Nonempty ((e i).rep ≅ F.obj i.rep)) :
    NormDivisibility L D ↔ NormDivisibility k C :=
  transport_iff f e fun i => norm_map f F hf (he i).some

theorem equivalence_iff [IsAlgClosed k] {A : Type*} [Category* A] [FusionCategory k A]
    (E : C ≌ A) [E.functor.Monoidal] [E.functor.Linear k] :
    NormDivisibility k A ↔ NormDivisibility k C := by
  let := Functor.additive_of_preserves_binary_products E.functor
  exact monoidal_iff (RingHom.id k) E.functor (fun z => by rw [E.functor.map_smul, E.functor.map_id]; rfl)
    (SimpleClass.equivOfEquivalence E) (fun i => ⟨SimpleClass.mapRepIso E.functor i⟩)

end CatLib.Frobenius.Fields
