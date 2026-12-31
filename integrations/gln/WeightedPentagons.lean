/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:33:03 +08:00
-/
import integrations.gln.WordPentagon
import Lean.Util.CollectAxioms

/-! # Pentagons with two marked weight bounds -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Growth
variable {m : ProfiniteInt₃} {f : F2}

open External.Companion.Weights Module
variable {ℓ p M : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ F2 V}

theorem generators (c : PlaceContinuous κ.toRingHom ρ) (u : End ℂ V) (a : F2 →ₜ* F2)
    (x : u * ρ fx = ρ (a fx) * u) (y : u * ρ fy = ρ (a fy) * u) :
    ∀ g, u * ρ g = ρ (a g) * u := by
  let S : Subgroup F2 := {
    carrier := {g | u * ρ g = ρ (a g) * u}
    one_mem' := by simp
    mul_mem' := by
      intro g h e d
      change u * ρ g = _ at e
      change u * ρ h = _ at d
      rw [mem_ofPred_eq,map_mul,map_mul,map_mul,← mul_assoc,e,mul_assoc,d,mul_assoc]
    inv_mem' := by
      intro g e
      change u * ρ g = _ at e
      have h := congrArg (fun z => ρ (a g⁻¹) * z * ρ g⁻¹) e
      simp only [mul_assoc,← map_mul,← mul_assoc (ρ (a g⁻¹)) (ρ (a g)),inv_mul_cancel,
        mul_inv_cancel,map_one,one_mul,mul_one] at h
      exact h.symm }
  exact K.f2_ind S ((PlaceContinuous.const u |>.mul c).closed_equal
    ((c.comp a.continuous).mul (.const _))) x y

omit [FiniteDimensional ℂ V] in
theorem tame_power {τ : Representation ℂ (P p) V} {r : F2}
    (c : PlaceContinuous κ.toRingHom τ) (h : τ (proj p r)^M = 1) (e : ∃ b, m = b^M) :
    τ (proj p (lp r m)) = τ (proj p r) := by
  obtain ⟨b,rfl⟩ := e
  have t : zp r (b^M) = (zp r b)^M := map_pow (Hat.lift (zpowersHom _ r)) _ _
  simp only [GrothendieckTeichmullerTheory.lp,t,map_mul,map_pow,
    order_in_range c h,one_mul,one_mul]

theorem Realized.word (r : Realized p m f) (hp : p.Prime) (ne : ℓ ≠ p)
    (pos : 0 < M) (e : ∃ b, m = b^M) : WeightedWord κ p M f := by
  intro W _ _ _ β v u c av s fix x y i j
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ,t,d⟩ := (primeToMap_comparison (P := F2) hp).descend c (av.primary c)
  have q (g : F2) : τ (proj p g) = β g := DFunLike.congr_fun d g
  have x' : τ (proj p fx)^M = 1 := (congrArg (· ^ M) (q fx)).trans x
  have y' : τ (proj p fy)^M = 1 := (congrArg (· ^ M) (q fy)).trans y
  have s' : Spanning τ v := fun S h => s S fun g => by rw [← q]; exact h _
  have i' : ∀ g, u.val * β g = β (act m f g) * u.val := by
    apply generators c
    · erw [act,K.ev_x,← q (lp fx m),tame_power t x' e,q]
      exact i
    · erw [act,K.ev_y,map_mul,map_mul,← q (lp fy m),tame_power t y' e,q,← map_mul,← map_mul]
      exact j
  obtain ⟨l,h,b⟩ := r.weights ne t s' fix pos x' y' fun g => by rw [q,q,i']
  rw [q] at h
  refine ⟨l,h,fun upper => ?_⟩
  have z := b upper
  have eq : Set.range τ = Set.range β := by
    rw [← d]
    exact (primeToMap_surjective.range_comp τ).symm
  rwa [semisimple_iff_trace_separates,eq,← semisimple_iff_trace_separates] at z

/-- The arithmetic choice of word is simultaneous for all systems at the
specified place with the stated residual and torsion conditions. -/
theorem weighted_pentagons : Growth.WeightedPentagons := by
  intro ℓ _ κ p hp ne M pos U o u
  obtain ⟨m,f,h,e,b,r⟩ := near hp o u M pos
  exact ⟨f,b,five h,r.word hp ne pos e⟩

open Lean in
run_cmd do
  for name in [``five, ``Realized.word, ``weighted_pentagons] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Tripod
