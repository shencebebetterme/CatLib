/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:17:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossObstruction

/-! # Mixed products leaving the preceding stage -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ

/-- If an actor outside the preceding stage sends x both to itself
and out of the orbit, the loop can be replaced by any target in
the orbit. The new outside output lies in the same orbit as the old one. -/
theorem translate_escape {n : ℕ} {x i a : I}
    (out : a ∉ T n) (loop : (B).Occurs a x x) (off : i ∉ piece C (n+1) x)
    (esc : (B).Occurs a x i) {y : I} (hy : y ∈ piece C (n+1) x) :
    ∃ z ∉ T n, (B).Occurs y (δ x) z ∧ (B).Occurs z x y ∧
      ∃ j ∈ piece C (n+1) i, j ∉ piece C (n+1) x ∧ (B).Occurs z x j := by
  obtain ⟨b,hb,mix⟩ := hy
  obtain ⟨z,baz,zy⟩ := ((B).occurs_assoc b a x y).mpr ⟨x,loop,mix⟩
  have bz := ((B).occurs_left_dual ..).mp baz
  have zo : z ∉ T n := fun hz => out ((closed_stage (B) n).mul
    ((closed_stage (B) n).dual (ad_le (B) (closed_stage (B) n) hb)) hz bz)
  obtain ⟨j,zj,ji⟩ := ((B).occurs_assoc (δ b) z x i).mp ⟨a,bz,esc⟩
  have jo : j ∉ piece C (n+1) x := fun hj => off
    (trans (B) (closed_stage (B) (n+1)) hj ⟨δ b,(closed_stage (B) _).dual hb,ji⟩)
  exact ⟨z,zo,((B).occurs_right_dual ..).mp zy,zy,j,
    back (B) (closed_stage (B) _) ⟨δ b,(closed_stage (B) _).dual hb,ji⟩,jo,zj⟩

/-- In a deep pair the obstruction prime divides the signed
multiplicity of a mixed constituent which itself branches out. -/
theorem CrossObstruction.deep_mixing {x : I} {V : Set I} {l : ℕ}
    (h : CrossObstruction x V l) {n : ℕ} {y : I}
    (dx : δ x = x) (pair : piece C (n+1) x = {x,y}) (deep : piece C 1 x ≠ {x,y}) :
    ∃ z ∉ T n, (B).Occurs y x z ∧ (l : ℤ) ∣ M y x z ∧
      ∃ j ∉ piece C (n+1) x, (B).Occurs z x j := by
  obtain ⟨_,a,_,out,_,loop,i,off,esc⟩ := (h.split n y pair).resolve_left fun e => deep e.1
  rw [← pair] at off
  obtain ⟨z,zo,hit,_,j,_,jo,zj⟩ := translate_escape out loop off esc
    (show y ∈ piece C (n+1) x by rw [pair]; simp)
  rw [dx] at hit
  have dv := (h.content pair).1
  rw [PairBlock.signedContent,h.dual n y pair] at dv
  exact ⟨z,zo,hit,dv.trans (gcd_dvd (mem_univ z)),j,jo,zj⟩

/-- In the degree-two spherical reduction, one such constituent
must occur at least three times in the mixed product. -/
theorem deep_multiplicity (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (gen : IsTensorGenerator x.rep) (sd : x.rep ≅ x.repᘁ)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    {n : ℕ} (pair : piece C (n+1) x = {x,y}) (deep : piece C 1 x ≠ {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ z ∉ T n, 3 ≤ fusionMultiplicity ℂ y.rep x.rep z.rep ∧
      ∃ j ∉ piece C (n+1) x, (B).Occurs z x j := by
  obtain ⟨V,_,l,h⟩ := cross_of_failure s x gen sd two fail
  have dx : δ x = x := by
    let := simple_rightDual ℂ x.rep
    simpa only [fusionDualClass,SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨sd.symm⟩
  obtain ⟨z,zo,hit,_,esc⟩ := h.deep_mixing dx pair deep
  refine ⟨z,zo,?_,esc⟩
  have ne : x ≠ y := by
    intro e
    obtain ⟨j,hj,vj⟩ := (h.signed (n+1)).meets x
    rw [pair,← e,Set.pair_eq_singleton,Set.mem_singleton_iff] at hj
    exact (h.signed (n+1)).outside (hj ▸ vj)
  have nz := (Perron.occurs ..).mp hit
  unfold Perron.N at nz
  have pos : fusionMultiplicity ℂ y.rep x.rep z.rep ≠ 0 := Nat.cast_ne_zero.mp nz
  by_contra! low
  apply fail
  apply PairBlock.of_content p hs s ne pair
  rw [two,PairBlock.content,dx]
  apply dvd_trans (gcd_dvd (mem_univ z))
  have eq := Perron.commutes_partner pair dx (h.dual n y pair) z
  unfold Perron.N at eq
  have same : fusionMultiplicity ℂ x.rep y.rep z.rep =
      fusionMultiplicity ℂ y.rep x.rep z.rep := by exact_mod_cast eq
  rw [same]
  have small : fusionMultiplicity ℂ y.rep x.rep z.rep = 1 ∨
      fusionMultiplicity ℂ y.rep x.rep z.rep = 2 := by omega
  rcases small with e | e <;> simp [e]

end CatLib.Frobenius.Tower
