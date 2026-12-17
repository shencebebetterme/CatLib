/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:03:59 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.RankFormulas
public import CatLib.FusionCategory.ModularHeight.BranchGram

/-! # Proposition 10.5. Bounds for a pointed local category of rank four -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open FusionCenter
variable {M : Witt.Model ℂ} {R : M.C} [MonObj R]

namespace Blocks
variable {I : Type} [Fintype I] {e : I ≃ SimpleClass (LocalModules R)} (B : Blocks e)

def vacuumIso (h : IsConnectedEtaleAlgebraObject ℂ R) :
    letI := LocalModules.braidedFusion ℂ R h
    ∀ u : I, e u = fusionUnitClass ℂ → ((e u).rep ≅ 𝟙_ (LocalModules R)) := by
  let := LocalModules.braidedFusion ℂ R h
  intro u hu
  exact eqToIso (congrArg SimpleClass.rep hu) ≪≫ fusionUnitClassRepIso ℂ

theorem occurs_iso (g : (Skeleton M.C)ˣ) {Y Z : M.C} (i : Y ≅ Z) :
    Occurs g Y ↔ Occurs g Z := by
  rw [occurs_iff_pos, occurs_iff_pos, (Linear.homCongr ℂ (Iso.refl _) i).finrank_eq]

theorem lifts_of_label (h : IsConnectedEtaleAlgebraObject ℂ R) :
    letI := LocalModules.braidedFusion ℂ R h
    letI := (LocalModules.braidedFusion ℂ R h).rigid
    ∀ (w : (Skeleton (LocalModules R))ˣ) (i : I), w.val = toSkeleton (e i).rep →
      w ^ 2 = 1 → B.Matches h w → B.Lifts (branch e i) := by
  let := LocalModules.braidedFusion ℂ R h
  let := (LocalModules.braidedFusion ℂ R h).rigid
  intro w i hi sq tw
  obtain ⟨E,o⟩ := (B.bounds h w sq tw).1
  let a := (LocalModules.forget R).mapIso
    ((fromSkeleton _).mapIso (eqToIso hi) ≪≫ fromSkeletonToSkeletonIso _)
  exact ⟨E.trans (Equiv.subtypeEquiv (Equiv.refl _) (fun g => occurs_iso (M := M) g a)),o⟩

/-- If the ambient group of invertibles is trivial, a nontrivial local
line has no lift. -/
theorem infinite_of_trivial (h : IsConnectedEtaleAlgebraObject ℂ R) :
    letI := LocalModules.braidedFusion ℂ R h
    letI := (LocalModules.braidedFusion ℂ R h).rigid
    ∀ (w : (Skeleton (LocalModules R))ˣ), orderOf w = 2 → B.Matches h w →
    (∀ g : (Skeleton M.C)ˣ, g = 1) → B.boundary.height = ⊤ := by
  let := h.1.1
  let := RightModules.rigid ℂ R h.1.2
  let := RightModules.fusion ℂ R h
  let := LocalModules.braidedFusion ℂ R h
  let := (LocalModules.braidedFusion ℂ R h).rigid
  intro w hw tw trivial
  obtain ⟨E,_⟩ := (B.bounds h w (hw ▸ pow_orderOf_eq_one w) tw).1
  apply (pivotalHeight_eq_top_iff _).mpr
  rintro ⟨p⟩
  obtain ⟨g,hg⟩ := E p
  have t := (occurs_iff_class R h w g).mp hg
  rw [trivial g,Units.val_one,map_one] at t
  have id : w = 1 := by
    apply Units.ext
    rw [Units.val_one, ← toSkeleton_fromSkeleton_obj w.val]
    change toSkeleton ((fromSkeleton _).obj w.val) = toSkeleton (𝟙_ (LocalModules R))
    apply toSkeleton_eq_toSkeleton_iff.mpr
    obtain ⟨j⟩ := toSkeleton_eq_toSkeleton_iff.mp (show
      toSkeleton ((fromSkeleton (LocalModules R)).obj w.val).obj =
        toSkeleton (𝟙_ (RightModules R)) from t.symm)
    exact ⟨ObjectProperty.isoMk (IsLocalModule R) j⟩
  simp [id] at hw

end Blocks

/-- Proposition 10.5, including the equality test at infinite height.
The vacuum column is obtained by modular commutation. The odd branches
are allowed to share constituents. -/
theorem proposition_10_5 {e : Fin 4 ≃ SimpleClass (LocalModules R)} (B : Blocks e)
    (h : IsConnectedEtaleAlgebraObject ℂ R) {r : RibbonStructure M.C} (hr : PositiveRibbon r)
    (left : ∀ i, Module.finrank ℂ (B.H i ⟶ B.H i) = Blocks.weight i)
    (odd : B.H 1 ≅ B.H 3)
    (q : Fin 4 → ℂ) (twist : ∀ i, r.θ.hom.app (branch e i) = q i • 𝟙 (branch e i))
    (distinct : ∀ i j, i ≠ j → (i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2) → q i ≠ q j) :
    letI := LocalModules.braidedFusion ℂ R h
    letI := (LocalModules.braidedFusion ℂ R h).rigid
    e 0 = fusionUnitClass ℂ → IsPointedTensorCategory (C := LocalModules R) →
    ∀ (w : (Skeleton (LocalModules R))ˣ), w.val = toSkeleton (e 2).rep →
    orderOf w = 2 → B.Matches h w →
    B.boundary.rank = 24 * Module.finrank ℂ (R ⟶ R) ∧ B.Lifts (branch e 2) ∧
    (∀ n : ℕ, B.boundary.height = n → 24 * 2 ^ n ≤ B.boundary.rank) ∧
    (B.boundary.height = ⊤ → 48 ≤ B.boundary.rank) ∧
    ((∀ g : (Skeleton M.C)ˣ, g = 1) → Module.finrank ℂ (R ⟶ R) = 2 →
      B.boundary.height = ⊤ ∧ B.boundary.rank = 48) := by
  let := LocalModules.braidedFusion ℂ R h
  let := (LocalModules.braidedFusion ℂ R h).rigid
  intro hu pt w hw o tw
  have sq : w ^ 2 = 1 := o ▸ pow_orderOf_eq_one w
  obtain ⟨S,comm,nz,col⟩ := exists_branchGram M.nd R h hr e 0 hu
  have sep i j ne test := hom_zero_of_scalar_ne r.θ.hom (twist i) (twist j) (distinct i j ne test)
  let v : branch e 0 ≅ R := (LocalModules.forget R).mapIso (Blocks.vacuumIso h 0 hu)
  have rows i := (row_sum_eq (branch e) 0 S comm (nz 0) (col pt)
    (fun j ne => sep j 0 ne (by simp)) i).trans (Linear.homCongr ℂ v v).finrank_eq
  have rank := B.cyclic_rank _ left odd sep rows
  obtain ⟨_,fin,_,inf⟩ := B.bounds h w sq tw
  refine ⟨rank,B.lifts_of_label h w 2 hw sq tw,fun n ht => ?_,fun ht => ?_,fun triv x => ?_⟩
  · rw [rank]
    exact Nat.mul_le_mul_left _ (fin n ht)
  · rw [rank]
    have := inf ht
    omega
  · exact ⟨B.infinite_of_trivial h w o tw triv, by rw [rank,x]⟩

end CatLib.PivotalHeight
