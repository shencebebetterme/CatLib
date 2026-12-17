/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:35:55 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeIsolation
public import CatLib.Modular.WZW.CharacterOrbitSpan
public import CatLib.Modular.WZW.AdditiveGenerators

/-! # Separating two closed-alcove points with fundamental characters

Every dominant top can be reached by tensoring fundamental representations.
Descending in height recovers all Weyl orbit evaluations. In particular,
when all fundamental characters are known, one probe distinguishes any
pair of distinct points of the closed alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits AlternatingFourier Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (t : DynkinType) (k : ℕ)
local notation "I" => Fin t.rank
local notation "L" => t.levelForm.lattice
local notation "V" => (I → ℕ) → ℂ

theorem probeValue_unit : t.probeValue k (𝟙_ (t.TypeOneModules k)) = 1 := by
  let : Fintype (𝟙_ (t.TypeOneModules k)).obj.Index := inferInstanceAs (Fintype Unit)
  funext b
  rw [t.probeValue_eq]
  change (∑ _i : Unit, t.probePhase k b (t.dynkinCoordinates.symm 0)) = 1
  have he := t.lattice_add 0 0
  rw [add_zero] at he
  have hz : t.dynkinCoordinates.symm 0 = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  rw [Fintype.sum_unique, hz]
  exact map_one (weightExponential t.levelForm.form (t.shiftedLevel k) (t.shiftWeight b))

theorem one_mem_probeSpace : (1 : V) ∈ t.probeSpace k := by
  let a := Weight.vacuum t k
  let : Fintype (𝟙_ (t.TypeOneModules k)).obj.Index := inferInstanceAs (Fintype Unit)
  let : Fintype a.integrableModule.obj.Index := a.alcoveFintype
  have eq : t.probeValue k a.integrableModule = t.probeValue k (𝟙_ (t.TypeOneModules k)) := by
    funext b
    rw [t.probeValue_eq, t.probeValue_eq]
    exact Weight.sum_degree_iso (X := a.integrableModule.obj) (Y := (𝟙_ (t.TypeOneModules k)).obj)
      ((QuantumGroup.Lusztig.typeOne _).ι.mapIso (LongestAction.vacuumUnitIso t k))
      (fun d => t.probePhase k b (t.dynkinCoordinates.symm d))
  rw [← t.probeValue_unit k, ← eq]
  exact mem_probeSpace a (a.hasAlcoveCharacter_of_minuscule (by intro i; simp [a]))

theorem orbitProbe_mem_of_tops (S : Submodule ℂ (V))
    (ht : ∀ a : I → ℤ, (∀ i, 0 ≤ a i) →
      ∃ Y : t.TypeOneModules k, ProbeTop Y a ∧ t.probeValue k Y ∈ S) (x : L) :
    t.orbitProbe k x ∈ S := by
  obtain ⟨w,hd,-⟩ := t.dominant_representative x
  rw [← t.orbitProbe_onLattice k w x]
  suffices ∀ m : ℕ, ∀ z : L, (∀ i, 0 ≤ t.dynkinCoordinates z i) →
      t.height (t.dynkinCoordinates z) ≤ m → t.orbitProbe k z ∈ S from
    this (t.height (t.dynkinCoordinates (t.onLattice w x))).toNat _ hd (by omega)
  clear hd w x
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hd hx
    obtain ⟨Y,hY,hy⟩ := ht _ hd
    let := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
    let μ := fun i => t.dynkinCoordinates.symm (Y.obj.p.degree i)
    apply t.mem_of_summands S (fun i => t.orbitProbe k (μ i))
    · rw [show (∑ i, t.orbitProbe k (μ i)) = _ from t.sum_orbitProbe k Y]
      exact S.smul_mem _ hy
    · obtain ⟨i,hi⟩ := hY.1
      exact ⟨i,by simp [μ,hi]⟩
    · intro i hi
      obtain ⟨w,hd',-⟩ := t.dominant_representative (μ i)
      let z := t.onLattice w (μ i)
      rw [← t.orbitProbe_onLattice k w (μ i)] at hi ⊢
      have he : t.height (t.dynkinCoordinates x) ≤ t.height (t.dynkinCoordinates z) := by
        by_contra! hlt
        have nn : 0 ≤ t.height (t.dynkinCoordinates z) := t.height_nonneg _ hd'
        exact hi (ih (t.height (t.dynkinCoordinates z)).toNat (by omega) z hd' (by omega))
      obtain ⟨e,he'⟩ := t.onLattice_word_exists k Y.obj Y.property w
      obtain ⟨j,hj⟩ := degree_of_proj Y (he' i)
        ((map_ne_zero_iff e e.injective).mpr (Y.obj.p.basis.ne_zero i))
      exact congrArg _ (t.dynkinCoordinates.injective
        (hj.symm.trans (hY.2 j (by rw [hj]; exact he))))

theorem probeValue_mem_of_fundamental (S : Subalgebra ℂ (V))
    (hf : ∀ i : I, ∃ Y : t.TypeOneModules k, ProbeTop Y (Pi.single i 1) ∧ t.probeValue k Y ∈ S)
    (Y : t.TypeOneModules k) : t.probeValue k Y ∈ S := by
  let := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
  have hc : (Fintype.card t.WeylGroup : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply (S.toSubmodule.smul_mem_iff hc).mp
  rw [← t.sum_orbitProbe k Y]
  refine S.toSubmodule.sum_mem fun i _ => t.orbitProbe_mem_of_tops k _ ?_ _
  intro a ha
  let P := fun b => ∃ X : t.TypeOneModules k, ProbeTop X b ∧ t.probeValue k X ∈ S
  have hz : P 0 := ⟨𝟙_ (t.TypeOneModules k), ⟨⟨(),rfl⟩, fun _ _ => rfl⟩,
    by rw [t.probeValue_unit]; exact S.one_mem⟩
  have hadd {b c : I → ℤ} (hb : P b) (hc : P c) : P (b+c) := by
    obtain ⟨X,hX,hx⟩ := hb
    obtain ⟨Z,hZ,hz⟩ := hc
    refine ⟨X ⊗ Z,hX.tensor hZ,?_⟩
    have e : t.probeValue k (X ⊗ Z) = t.probeValue k X * t.probeValue k Z :=
      funext fun d => probeValue_tensor d X Z
    exact e.symm ▸ S.mul_mem hx hz
  let b : Weight t (t.level (fun i => (a i).toNat)) := ⟨_,le_rfl⟩
  have hb : ∀ c : Weight t (t.level b.val), P c.degree := by
    refine (Weight.fundamental_generates t _).induction (P := fun c => P c.degree) hz ?_
    intro j c d h hd
    have e : d.degree = Pi.single j.val 1 + c.degree := by
      ext l
      simp [Weight.degree, ← h, fundamental, Pi.single_apply]
    rw [e]
    exact hadd (hf _) hd
  have e : b.degree = a := funext fun i => Int.toNat_of_nonneg (ha i)
  exact e ▸ hb b

theorem probeSpace_separates (hk : 1 ≤ k)
    (hf : ∀ i : I, ∃ c : Weight t k, c.val = Pi.single i 1 ∧ c.HasAlcoveCharacter)
    {a b : Weight t (k+1)} (hab : a ≠ b) :
    ∃ g ∈ t.probeSpace k, g a.val ≠ g b.val := by
  by_contra! h
  let S : Subalgebra ℂ (V) :=
    { carrier := {g | g a.val = g b.val}
      mul_mem' := fun hx hy => congrArg₂ (· * ·) hx hy
      add_mem' := fun hx hy => congrArg₂ (· + ·) hx hy
      algebraMap_mem' := fun _ => rfl }
  obtain ⟨Y,hY⟩ := t.exists_probe_ne k hk hab
  apply hY
  refine t.probeValue_mem_of_fundamental k S ?_ Y
  intro i
  obtain ⟨c,hc,hw⟩ := hf i
  have he : (Pi.single i 1 : I → ℤ) = c.degree := by
    ext j
    simp [Weight.degree,hc,Pi.single_apply]
  rw [he]
  let : Simple c.integrableModule.obj := inferInstanceAs (Simple c.alcoveModule)
  exact ⟨c.integrableModule, ProbeTop.simple c.alcoveVector_highest c.coord_factorial_ne_zero,
    h _ (mem_probeSpace _ hw)⟩

section
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Two remaining defects can be separated by one fundamental probe and
the unit. The two classes may be empty. -/
theorem difference_eq_zero_of_two (hk : 1 ≤ k)
    (hf : ∀ i : I, ∃ c : Weight t k, c.val = Pi.single i 1 ∧ c.HasAlcoveCharacter)
    (a b : Weight t k) (hb : b.HasAlcoveCharacter)
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (P Q : Weight t (k+1) → Prop)
    (hs : ∀ x, probeDifference hk a b f x ≠ 0 → P x ∨ Q x)
    (hp : ∀ x y, P x → P y → x = y) (hq : ∀ x y, Q x → Q y → x = y)
    (x : Weight t (k+1)) : probeDifference hk a b f x = 0 := by
  by_contra hx
  apply hx
  by_cases hy : ∃ y, probeDifference hk a b f y ≠ 0 ∧ x ≠ y
  · obtain ⟨y,hy,hne⟩ := hy
    obtain ⟨g,hg,ne⟩ := t.probeSpace_separates k hk hf hne
    have hm := (t.probeSpace k).sub_mem hg
      ((t.probeSpace k).smul_mem (g y.val) (t.one_mem_probeSpace k))
    refine isolate_probe hk a b f e hb x hm (by simpa using sub_ne_zero.mpr ne) ?_
    intro z hz he
    have hzy : z ≠ y := by rintro rfl; exact he (by simp)
    rcases hs x hx with px|qx
    · rcases hs y hy with py|qy
      · exact (hne (hp x y px py)).elim
      exact (hs z hz).elim (fun pz => hp z x pz px) (fun qz => (hzy (hq z y qz qy)).elim)
    · rcases hs y hy with py|qy
      · exact (hs z hz).elim (fun pz => (hzy (hp z y pz py)).elim) (fun qz => hq z x qz qx)
      exact (hne (hq x y qx qy)).elim
  exact isolate_probe hk a b f e hb x (t.one_mem_probeSpace k) one_ne_zero
    (fun z hz _ => by_contra fun h => hy ⟨z,hz,Ne.symm h⟩)

end

end CatLib.WZW.DynkinType
