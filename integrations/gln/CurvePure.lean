/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:01:08 +08:00
-/
import integrations.gln.Reducible
import integrations.gln.InertiaRanks

/-! # Weight zero at all good places from a single test point

The determinant of each irreducible summand determines the norm of
its constant twist. A single test of weight zero therefore suffices.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory FunctionFieldLFunctionRoots
open CommonElement
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k K k' K' : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Field k'] [Finite k'] [Field K'] [Algebra k' K']
  {p t ℓ : ℕ} [Fact p.Prime] [Fact t.Prime] [Fact ℓ.Prime] [CharP k t] [CharP k' t]
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ τ : Representation ℂ (GK K) V}
  {v z : P k K} {x y : GK K}

omit [Finite k] in
theorem unram_local (c : PlaceContinuous κ.toRingHom ρ)
    (h : ∀ g ∈ (places k K).inertia v, ρ g = 1) : (localSystem c).Unr v := by
  intro w hw g hg
  apply Units.ext
  change matrixPlace V κ (ρ g) = 1
  rw [h g ⟨w,hw,hg⟩,map_one]

omit [Finite k] in
theorem system_finite (c : PlaceContinuous κ.toRingHom ρ)
    {S : Set (P k K)} (few : S.Finite)
    (h : ∀ v ∉ S, ∀ g ∈ (places k K).inertia v, ρ g = 1) :
    ((localSystem c).Ram k).Finite := by
  apply (few.image (fun v => v.val)).subset
  rintro _ ⟨v,rfl,hv⟩
  exact ⟨v,Classical.byContradiction fun z => hv (unram_local c (h v z)),rfl⟩

theorem pure_matrix (lc : LC) (k0 : K0) (global : B.IsFunField k K)
    (hp : (p : k) ≠ 0) {d : ℕ} (σ : Gal K p d) (f : (σ.Ram k).Finite)
    (io : PadicAlgCl p →+* ℂ) (hx : x ∈ (places k K).frobenius v)
    (u : ∀ a ∈ (σ.ρ x).val.charpoly.roots, ‖io a‖ = 1)
    (unz : σ.Unr z) (hy : y ∈ (places k K).frobenius z) :
    ∀ a ∈ (σ.ρ y).val.charpoly.roots, ‖io a‖ = 1 := by
  obtain ⟨s,hs,g,hg,rfl⟩ := hx
  obtain ⟨N,r,σ',a,_,b,c⟩ := decompose k0 global hp io σ f
    (B2.one_le_place_degree ‹_› global v) (actsAsPowerOnRootsOfUnity_of_frobAt global v hs hg) u
  obtain ⟨t,ht,j,hj,rfl⟩ := hy
  rw [c j z.deg (actsAsPowerOnRootsOfUnity_of_frobAt global z ht hj)]
  intro a' m
  obtain ⟨i,_,m⟩ := Multiset.mem_sum.mp m
  obtain ⟨b',mem,rfl⟩ := Multiset.mem_map.mp m
  obtain ⟨τ,_,_,roots⟩ := companion_of_LC lc global hp hp (σ' i) (b i).1 (RingHom.id _)
  obtain ⟨A,r,_,pure⟩ := roots z ((b i).2.2 z unz)
  rw [r.2 t ht j hj] at mem
  rw [map_mul,norm_mul,map_pow,norm_pow,(b i).2.1,one_pow,one_mul,pure _ mem io]

theorem pure_at_good (lc : LC) (k0 : K0) (global : B.IsFunField k K)
    (hp : (p : k) ≠ 0) (c : PlaceContinuous κ.toRingHom ρ)
    {S : Set (P k K)} (few : S.Finite)
    (h : ∀ v ∉ S, ∀ g ∈ (places k K).inertia v, ρ g = 1)
    (hx : x ∈ (places k K).frobenius v) (u : PureAt ρ x)
    (unz : ∀ g ∈ (places k K).inertia z, ρ g = 1)
    (hy : y ∈ (places k K).frobenius z) : PureAt ρ y := by
  have a := pure_matrix (y := y) (z := z) lc k0 global hp (localSystem c) (system_finite c few h)
    κ.symm.toRingHom hx
  have e (g : GK K) : ((localSystem c).ρ g).val.charpoly.roots =
      (ρ g).charpoly.roots.map κ := by
    change (matrixPlace V κ (ρ g)).charpoly.roots = _
    rw [matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map]
    rfl
  rw [e] at a
  have b := a (by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp hz
    simpa using u d hd) (unram_local c unz) hy
  rw [e] at b
  intro z hz
  simpa using b (κ z) (Multiset.mem_map_of_mem _ hz)

open Lean in
run_cmd do
  for name in [``pure_at_good] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
