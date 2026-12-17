/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:36:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTraceAdjunction
public import CatLib.FusionCategory.Frobenius.ModuleCategory

/-! # Reading a restricted adjunction in another linking category

In the linking category of E and EJ the two diagonal entries act by
endofunctors. We require the identifications of the individual cups and
caps with the adjunction maps. The equality of the two trace scalars
and integrality then follow from the §9 graded corner.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalTrace
open CategoryTheory MonoidalCategory FusionCenter BlockMorita
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

section Realization
variable {B D : Type*} [Category* B] [MultifusionCategory ℂ B] [Category* D]
    [Preadditive D] [Linear ℂ D] {U H : B} {X Y : D}

/-- Diagonal evaluation in a linking category, with the identifications
of the cup and cap stated separately. The maps in the target need not
be endomorphisms of an object in the original category. -/
structure Realization (u : Retract U (𝟙_ B)) (a : 𝟙_ B ⟶ H) (b : H ⟶ 𝟙_ B)
    (i : X ⟶ Y) (r : Y ⟶ X) where
  eval : B ⥤ D
  [additive : eval.Additive]
  [linear : eval.Linear ℂ]
  unit : eval.obj U ≅ X
  product : eval.obj H ≅ Y
  cup : eval.map (u.i ≫ a) ≫ product.hom = unit.hom ≫ i
  cap : eval.map (b ≫ u.r) ≫ unit.hom = product.hom ≫ r

attribute [instance] Realization.additive Realization.linear

/-- The scalar comparison follows by composing the two squares. -/
theorem Realization.scalar [Simple U] {u : Retract U (𝟙_ B)}
    {a : 𝟙_ B ⟶ H} {b : H ⟶ 𝟙_ B} {i : X ⟶ Y} {r : Y ⟶ X}
    (R : Realization u a b i r) :
    i ≫ r = unitComponent ℂ u (End.of (a ≫ b)) • 𝟙 X := by
  apply (cancel_epi R.unit.hom).mp
  rw [← Category.assoc, ← R.cup, Category.assoc, ← R.cap, ← Category.assoc,
    ← R.eval.map_comp, Category.assoc, ← Category.assoc a, ← unitComponent_spec ℂ u,
    R.eval.map_smul, R.eval.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

end Realization


section Pairings
variable {B : Type*} [Category* B] [MultifusionCategory ℂ B]
    {U V X Y Z : B} [Simple U] [Simple V]
    (u : Retract U (𝟙_ B)) (v : Retract V (𝟙_ B))

/-- Both endpoint scalars are invariant under a simultaneous change of dual. -/
theorem pairing_congr [a : ExactPairing X Y] [b : ExactPairing Y X] (e : Z ≅ Y) :
    blockPairingNorm ℂ u v (exactPairingCongrRight e : ExactPairing X Z)
      (exactPairingCongrLeft e : ExactPairing Z X) = blockPairingNorm ℂ u v a b := by
  have h₁ : (a.coevaluation' ≫ X ◁ e.inv) ≫ X ◁ e.hom ≫ b.evaluation' =
      a.coevaluation' ≫ b.evaluation' := by
    rw [Category.assoc, ← Category.assoc (X ◁ e.inv), ← whiskerLeft_comp, Iso.inv_hom_id]
    simp
  have h₂ : (b.coevaluation' ≫ e.inv ▷ X) ≫ e.hom ▷ X ≫ a.evaluation' =
      b.coevaluation' ≫ a.evaluation' := by
    rw [Category.assoc, ← Category.assoc (e.inv ▷ X), ← comp_whiskerRight, Iso.inv_hom_id]
    simp
  exact congrArg₂ (· * ·) (congrArg (fun f => unitComponent ℂ u (End.of f)) h₁)
    (congrArg (fun f => unitComponent ℂ v (End.of f)) h₂)

/-- No compatibility of chosen dual objects between the two linking
categories is necessary. -/
theorem pairing_norm [Simple X] (a : ExactPairing X Y) (b : ExactPairing Y X)
    (s : X ≅ (doubleDual B).obj X) :
    blockPairingNorm ℂ u v a b = blockNormOfIso ℂ u v s := by
  let c := HasRightDual.exact (X := X)
  let e := rightDualIso c a
  let d := @exactPairingCongrLeft B _ _ _ _ _ b e
  let z := HasRightDual.exact (X := (Xᘁ : B))
  have eq := pairing_congr u v (a := a) (b := b) e
  rw [show @exactPairingCongrRight B _ _ _ _ _ a e = c from
    exactPairingCongrRight_rightDualIso c a] at eq
  rw [← eq, blockNormOfIso_independent ℂ u v s (rightDualIso d z)]
  exact congrArg (blockPairingNorm ℂ u v c) (exactPairingCongrRight_rightDualIso d z).symm

end Pairings

section Corner
universe u₁ v₁ u₂ v₂
variable (C : Type*) [Category* C] [FusionCategory ℂ C]
    {P Q : Type*} [Category* P] [Category* Q] [Preadditive P] [Preadditive Q]
    [Linear ℂ P] [Linear ℂ Q] {F : P ⥤ Q} {G : Q ⥤ P}

/-- The input from §9. A linking presentation of the given pair of
adjunctions admits the graded corner of §9.3. The four comparison
squares specify which duality maps are represented. No trace value
or divisibility is included. -/
def PairedCorner (d : F ⊣ G) (e : G ⊣ F) : Prop :=
  ∃ (N : Type u₁) (_ : Category.{v₁} N) (_ : Abelian N) (_ : Linear ℂ N)
    (_ : FiniteAbelianCategory ℂ N) (_ : MonoidalLeftAction C N)
    (B : Type u₂) (_ : Category.{v₂} B) (_ : MultifusionCategory ℂ B)
    (U V : B) (_ : Simple U) (_ : Simple V) (u : Retract U (𝟙_ B)) (v : Retract V (𝟙_ B))
    (L : ModuleLink C N u v) (m : N → ℝ) (K : N) (_ : Simple K)
    (Y : B) (a : ExactPairing (L.image K) Y) (b : ExactPairing Y (L.image K)),
      L.HasGradedCorner m ∧
      Nonempty (Realization u a.coevaluation' b.evaluation' d.unit e.counit) ∧
      Nonempty (Realization v b.coevaluation' a.evaluation' e.unit d.counit)

variable {C}

private theorem unique_scalar {X : P} (nz : 𝟙 X ≠ 0) {a b : ℂ}
    (e : a • 𝟙 (𝟭 P) = b • 𝟙 (𝟭 P)) : a = b :=
  smul_left_injective ℂ nz (NatTrans.congr_app e X)

/-- Apply the old graded-corner theorem to the product of the two
adjunction scalars. Nonzero test objects suffice to detect the scalars. -/
theorem PairedCorner.divides {d : F ⊣ G} {e : G ⊣ F} (w : PairedCorner C d e)
    (h : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T], Divisibility T)
    {X : P} {Y : Q} (nx : 𝟙 X ≠ 0) (ny : 𝟙 Y ≠ 0)
    {l r : ℂ} (left : d.unit ≫ e.counit = l • 𝟙 (𝟭 P))
    (right : e.unit ≫ d.counit = r • 𝟙 (𝟭 Q))
    (t : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / (l * r)) := by
  obtain ⟨N, cN, abN, linN, finN, actN, B, cB, bB, U, V, sU, sV, u, v, L, m, K, sK, Z, a, b,
    corner, ⟨R⟩, ⟨S⟩⟩ := w
  have eq : l * r = L.squaredNorm K := by
    let := L.image_simple K
    let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) (L.image K)).some
    rw [L.squaredNorm_eq K s, ← pairing_norm u v a b s]
    exact congrArg₂ (· * ·) (unique_scalar nx (left.symm.trans R.scalar))
      (unique_scalar ny (right.symm.trans S.scalar))
  rw [eq]
  exact L.divides_of_corner h corner t K

end Corner

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {E : ObjectProperty A} [ObjectProperty.TensorLE E E E] [E.IsStableUnderRetracts]
    {J : A}

/-- The §9 input for precisely the adjunctions constructed on the orbit.
The functors and the two pairs of maps are fixed before asking for a corner. -/
def OrbitCorner.{a,b,c,d} (C : Type*) [Category* C] [FusionCategory ℂ C]
    (h : E (J ⊗ (Jᘁ : A))) (s : J ≅ (doubleDual A).obj J) : Prop :=
  PairedCorner.{a,b,c,d} C (adj (forward E J) (back h) (HasRightDual.exact (X := J)))
    (adj (back h) (forward E J) (reversePairing s))

theorem sub_id_ne_zero {P : ObjectProperty A} {W : A} [Simple W] (hw : P W) :
    𝟙 (⟨W, hw⟩ : P.FullSubcategory) ≠ 0 :=
  fun eq => id_nonzero W (congrArg (fun f => f.hom) eq)

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {U V : A} [Simple U] [Simple V] [Simple J]
    {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

/-- Transfer the squared quotient from the restricted corner to the
original block. The endpoints are allowed to coincide. -/
theorem categorical_of_orbit
    (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T], Divisibility T)
    (hu : E U) (he : E ≤ block u u) (hj : block u v J)
    {h : E (J ⊗ (Jᘁ : A))} {s : J ≅ (doubleDual A).obj J}
    (corner : OrbitCorner C h s)
    (t : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / blockNormOfIso ℂ u v s) := by
  let a := HasRightDual.exact (X := J)
  let b := reversePairing s
  have left := adj_scalar (forward E J) (back h) u a b (fun W hw => (he W hw).2)
  have right := adj_scalar (back h) (forward E J) v b a
    (fun W hw => (orbit_supported he hj W hw).2)
  exact PairedCorner.divides corner global (sub_id_ne_zero hu)
    (sub_id_ne_zero (orbit_mem hu hj)) left right t

end CatLib.Frobenius.LocalTrace
