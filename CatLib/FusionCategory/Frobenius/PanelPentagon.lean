/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:27:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LastPanel
public import CatLib.FusionCategory.Frobenius.PanelReads

/-! # Deriving the Hochschild chamber identities from five-cut period identities -/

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


open groupCohomology

theorem pentagon_of_cuts (N : Normalizations τ σ) (b' : cocycles₁ (Rep.of σ.dual))
    (h : FiveCuts τ σ N b') :
    PentagonOnWords Q c (wordSamples Q τ t σ L N b') := by
  intro a b d e s u v x y z ha hb hd he hs hc φ
  have pos : Positive a b d e s := ⟨ha,hb,hd,he,hs⟩
  let W := flat u v x y z
  have hw : content w ∘ τ = content (concat u.seq v.seq) + content x.seq +
      content y.seq + content z.seq := by
    rw [content_concat,u.degree,v.degree,x.degree,y.degree,z.degree,hc]
  obtain ⟨o⟩ := disk_order τ _ _ _ _ hw
  let ψ := (flatten Q u v x y z).hom
  let v₀ := (modelSpace F E τ W).symm (φ ≫ ψ) ≫ (o.iso F).inv
  have hv : modelSpace F E τ W (v₀ ≫ (o.iso F).hom) = φ ≫ ψ := by
    unfold v₀
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,
      LinearEquiv.apply_symm_apply]
  have hn : a.1+b.1+d.1+e.1+s.1 = n := o.size
  have end_eq (j : ℕ) : Cuts.loop r w o.home j n =
      Cuts.loop r w o.home j (a.1+b.1+d.1+e.1+s.1) := congrArg _ hn.symm
  refine h o.home s.1 (s.1+e.1) (s.1+e.1+d.1) (s.1+e.1+d.1+b.1)
    hs (by omega) (by omega) (by omega) (by omega) v₀ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [end_eq]
    refine Panel.reads F E τ r σ action t ht o (join u v) x y z
      (panel0 Q u v x y z pos) ?_ N b' φ v₀ hv
    simp only [Active,merge,hc]
    exact ⟨by omega,hd,he,hs,True.intro⟩
  · rw [end_eq]
    refine Panel.reads F E τ r σ action t ht o u (join v x) y z
      (panel1 Q u v x y z pos) ?_ N b' φ v₀ hv
    simp only [Active,merge,hc]
    exact ⟨ha,by omega,he,hs,by ac_rfl⟩
  · rw [end_eq]
    refine Panel.reads F E τ r σ action t ht o u v (join x y) z
      (panel2 Q u v x y z pos) ?_ N b' φ v₀ hv
    simp only [Active,merge,hc]
    exact ⟨ha,hb,by omega,hs,by ac_rfl⟩
  · rw [end_eq]
    refine Panel.reads F E τ r σ action t ht o u v x (join y z)
      (panel3 Q u v x y z pos) ?_ N b' φ v₀ hv
    simp only [Active,merge,hc]
    exact ⟨ha,hb,hd,by omega,by ac_rfl⟩
  · refine Panel.reads F E τ r σ action t ht o (join z u) v x y
      (panel4 Q u v x y z pos) ?_ N b' φ v₀ hv
    simp only [Active,merge,hc]
    exact ⟨by omega,hb,hd,he,by ac_rfl⟩

theorem relations_of_five (hr : 0 < r) (h : FivePeriods τ σ) :
    Relations Q τ t σ L hr t.toPivotal := by
  intro b'
  obtain ⟨N,rev,test⟩ := h b'
  refine ⟨N,cyclic_of_paths Q τ t σ L hr ht (standard_paths F E τ r σ action t ht) N rev b',?_⟩
  rw [Spelling.pentagon_iff Q t ht,raw_samples]
  exact pentagon_of_cuts F E τ r σ action t ht N b' test

end CatLib.Frobenius.Disk
