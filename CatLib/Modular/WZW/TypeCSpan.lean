module

public import CatLib.Modular.WZW.CharacterOrbitSpan
public import CatLib.Modular.WZW.TypeCSubset

/-! # Exterior polynomial coefficients in the type C probe span

The elementary symmetric coefficient of degree `r` in the signed vector
letters is a linear combination of the first `r` fundamental probes and
the unit. This identity holds at arbitrary dominant weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open Finset DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "J" => Bool × Fin n
local notation "E" => exterior hn hk

/-- The span of the fundamental probes up to order `r`, starting with the unit. -/
abbrev exteriorSpan (r : ℕ) : Submodule ℂ ((Fin n → ℕ) → ℂ) :=
  Submodule.span ℂ (Set.range (fun j : Fin (r+1) =>
    (T).probeValue k ((E) j.val).integrableModule))

theorem subsetOrbit_mem (r : ℕ) (s : Finset (J)) (hs : s.card = r) :
    (T).orbitProbe k (subsetWeight hn s) ∈ exteriorSpan hn hk r := by
  obtain ⟨w,hd,-⟩ := (T).dominant_representative (subsetWeight hn s)
  obtain ⟨p,hp⟩ := subsetWeight_orbit hn w
  rw [← (T).orbitProbe_onLattice k w, hp]
  rw [hp] at hd
  obtain ⟨u,_,hur,he⟩ := dominant_subset hn hk _ hd
  rw [card_map,hs] at hur
  rw [he]
  apply (T).orbitProbe_mem
  intro b hl ht
  obtain ⟨v,hv,rfl⟩ := eq_exterior_of_level hn hk b (hl.trans (exterior_level hn u))
  have hvr : v ≤ r := by
    by_contra! h
    exact (exterior_height_lt hn hk (hur.trans_lt h) hv).not_ge ht
  exact Submodule.subset_span (Set.mem_range_self (f := fun j : Fin (r+1) =>
    (T).probeValue k ((E) j.val).integrableModule) ⟨v,Nat.lt_succ_of_le hvr⟩)

/-- All coefficients needed for interpolation are available from actual probes. -/
theorem elementary_mem (r : ℕ) (_hr : r ≤ n) :
    (fun b => elementary hn k b r) ∈ Submodule.span ℂ (Set.range (fun j : Fin (r+1) =>
      (T).probeValue k ((E) j.val).integrableModule)) := by
  let := (T).weylFintype
  have hc : (Fintype.card (T).WeylGroup : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  apply ((exteriorSpan hn hk r).smul_mem_iff hc).mp
  have he : (Fintype.card (T).WeylGroup : ℂ) • (fun b => elementary hn k b r) =
      ∑ s ∈ powersetCard r (univ : Finset (J)), (T).orbitProbe k (subsetWeight hn s) := by
    funext b
    simp only [Pi.smul_apply, Finset.sum_apply, orbitProbe]
    rw [sum_comm]
    simp_rw [elementary_weyl]
    rw [sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  rw [he]
  exact (exteriorSpan hn hk r).sum_mem fun s hs =>
    subsetOrbit_mem hn hk r s (mem_powersetCard.mp hs).2

end CatLib.WZW.TypeC
