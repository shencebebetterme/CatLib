/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:29:46 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Representative
public import CatLib.FusionCategory.Dimension.LocalGlobal

/-! # Condensation realizes multiplication on marked pointed extensions -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
variable [CharZero k] {B : Type u} [CommGroup B] [Finite B]
open Witt
namespace Base
variable {S : Base k B} {X Y : S.Extension} {Z : Witt.Model k}
  (p : Witt.Product X.model Y.model Z)
  {T W : LagrangianExtension k B}

def Induces (a : S.Components) (i : LinearBraidedEmbedding k S.P.carrier Z.C)
    (A : Z.C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) : Prop :=
  letI := ha.1.1
  letI := LocalModules.braidedFusion k A ha
  letI := (LocalModules.braidedFusion k A ha).rigid
  ∃ c : ∀ V, Centralizes (i.F.obj V) A,
    Represents a (Z.condense A ha) (LocalModules.freeOn i.F A c)

/-- Any connected étale algebra of the right dimension supported on the
anti-diagonal gives the required marked product by free induction. -/
theorem condensation (L : LinearBraidedEmbedding k S.P.carrier Z.C)
    (l : ∀ χ, images (S := S) L χ = antiMap p χ)
    (A : Z.C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
    (da : fusionFPDim k A = Nat.card B) (m : L.F.essImage A) :
    Induces (component X * component Y) (first p) A ha := by
  obtain ⟨T,a⟩ := X.presentation
  obtain ⟨W,b⟩ := Y.presentation
  obtain ⟨D,u,j,q,r,h⟩ := fiber_embedding p a b L l
  obtain ⟨R,f,s,t,o,mul⟩ := marked_contraction T W
  let := ha.1.1
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  obtain ⟨V,⟨g⟩⟩ := m
  have c (U : D.carrier) : Centralizes (j.F.obj U) A := (h V U).symm.of_mono_right g.inv
  have hχ (χ : B →* kˣ) := (r χ).trans (first_pair p χ)
  generalize first p = i at hχ ⊢
  obtain ⟨d,y⟩ := free_marks (S := S) (D := D) (Z := Z) i j
    (fun χ => u (leftLabel T W χ)) hχ A c
    (pair_labels p a b).1 ha
  let F := LocalModules.freeOn j.F A c
  let w := (Units.map (Skeleton.monoidHom F)).comp u.toMonoidHom
  have val (x : T.fiber W) : raw k (LocalModules A) (w x) = R.form.q (f x) :=
    (raw_map (k := k) F (u x)).trans ((q x).trans (t x).symm)
  have dim : fusionGlobalFPDim (C := LocalModules A) k = Nat.card R.E := by
    rw [LocalModules.globalFPDim k A ha Z.nd,pair_dimension p,da,R.size,Nat.cast_pow]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  obtain ⟨pt,e,eq,ex⟩ := recognize R.form R.metric f s w val dim
  exact ⟨d,represents_of_labels a b (Z.condense A ha) (LocalModules.freeOn i.F A d)
    R mul pt e eq (fun χ => (congrArg e (o χ).symm).trans ((ex _).trans (y χ)))⟩

end Base
end CatLib.PointedBraidedFusion