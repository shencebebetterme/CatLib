/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:24:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Panel
public import CatLib.FusionCategory.Frobenius.FivePeriods
public import CatLib.FusionCategory.Frobenius.AlternateInput

/-! # A panel of the chamber evaluates the corresponding period -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}



open Sphere Spelling
variable [Fintype I] [Fintype K] {w : Fin n → I} (r : ℕ)
local notation "Q" => modelColors F E τ
local notation "π" => projection r (stabilizer w)
local notation "c" => content w ∘ τ
variable (σ : Representation ℂ (Colored r w) (𝟙_ D ⟶ word F w))
    (action : ∀ g v, σ (projection r (stabilizer w) g) v = v ≫ coloredMove F w g)
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ modelColors F E τ) = 𝟙 _)
local notation "L" => standardDisks F E τ r σ action t ht


def Order.home {v : Fin m → I} (o : Order w v) : GroupOn n :=
  match o with
  | .braid _ g _ => g⁻¹

omit [Fintype I] in
theorem Order.size {v : Fin m → I} (o : Order w v) : m = n := by
  cases o
  rfl

omit [Fintype I] in
theorem Order.pull_loop {v : Fin m → I} (o : Order w v) (i j : ℕ) :
    π (o.pull (includePure v (Cuts.between m i j))) = Cuts.loop r w o.home i j := by
  cases o
  rfl

open groupCohomology
variable {W : Fin m → K} (o : Order w (τ ∘ W))
    {a b d e : Index K} (u : Spelling a) (v : Spelling b) (x : Spelling d) (y : Spelling e)
    {U : C} {φ : U ≅ word (modelColors F E τ) W}
    {s : U ⟶ Spelling.four (modelColors F E τ) u v x y} {i j k l : ℕ}

theorem Panel.reads (h : Panel Q u v x y W φ s i j k l) (ha : Active c a b d e)
    (N : Normalizations τ σ) (b' : cocycles₁ (Rep.of σ.dual)) (z : 𝟙_ C ⟶ U)
    (v₀ : 𝟙_ D ⟶ word F w) (hv : modelSpace F E τ W (v₀ ≫ (o.iso F).hom) = z ≫ φ.hom) :
    Reads τ σ N b' v₀ (Cuts.loop r w o.home i j) (Cuts.loop r w o.home k l)
      (wordSamples Q τ t σ L N b' u v x y (z ≫ s)) := by
  obtain ⟨f,⟨γ,hγ,hl,hr⟩,hf⟩ := h.align_to Q u v x y (chosen a) (chosen b) (chosen d) (chosen e)
  let o' := Classical.choice (active_order τ _ _ _ _ ha)
  obtain ⟨g,hg,H⟩ := hγ.transport F E τ r o o'
  refine ⟨⟨a,b,d,e,ha⟩,π g,?_,?_,?_⟩
  · change π g * _ = standard τ r a b d e ha (Four.zero r) * π g
    have h₀ := ((endpoints_iff r τ _ _ _ _ o' _).mp (slice_endpoints r τ _ _ _ _ o')).1
    unfold standard
    rw [h₀,← Order.pull_loop]
    exact H (includePure W (Cuts.between m i j)) (atZero _ _ _ _)
      (middlePair b.1 d.1 e.1) (zero_interval _ _ _ _) hl
  · change π g * _ = standard τ r a b d e ha (Four.one r) * π g
    have h₁ := ((endpoints_iff r τ _ _ _ _ o' _).mp (slice_endpoints r τ _ _ _ _ o')).2
    unfold standard
    rw [h₁,← Order.pull_loop]
    exact H (includePure W (Cuts.between m k l)) (atOne _ _ _ _)
      (firstPair a.1 b.1 d.1 e.1) (one_interval _ _ _ _) hr
  · unfold wordSamples
    rw [dite_eq_left ha,alternate_standard,action]
    apply congrArg ((N a b d e ha).period (Boundary.restrict b' (standard τ r a b d e ha)))
    apply (coordinates F E τ _ _ _ _ o').injective
    rw [LinearEquiv.apply_symm_apply]
    simp only [coordinates,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_inv,
      Category.id_comp,Iso.symm_hom]
    erw [hg,hv,Category.assoc z φ.hom,hf,Category.assoc z ((s ≫ _) ≫ _),Category.assoc (s ≫ _),Iso.hom_inv_id]
    simp only [Category.assoc,Category.comp_id]

end CatLib.Frobenius.Disk
