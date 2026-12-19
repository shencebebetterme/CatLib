/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:17:54 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.Input
public import CatLib.GroupTheory.Naidu.Restriction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Realizing prescribed scalar functors by a section of the dual -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

namespace Data
variable (t : Data π q ω θ) (u : Section π) (s : Section q)
    (p : Function.Bijective t.pairing)

include s p in
theorem realize_eta (m : Input u ω) (eq : t.μ = m.μ) :
    ∃ v : Section q, t.input u v = m := by
  have ex (x : K) : ∃ b : B, q b = x ∧ (x = 1 → b = 1) ∧
      ∀ y g, t.ζ u b y g = m.η x y g := by
    by_cases hx : x = 1
    · subst x
      refine ⟨1,map_one _,fun _ => rfl,fun y g => ?_⟩
      have e := t.eta_unit u s y g
      rw [η,s.unit] at e
      rw [m.unit,e]
    let f (y : K) (g : G) := m.η x y g / t.η u s x y g
    have law (y : K) (g i : G) : f y g * f (y*π g) i = f y (g*i) := by
      have a := congrArg Additive.ofMul (m.relation x y g i)
      have b := congrArg Additive.ofMul (t.eta_relation u s x y g i)
      apply Additive.ofMul.injective
      simp only [f,eq,ofMul_mul,ofMul_div] at a b ⊢
      linear_combination (norm := abel) a - b
    have norm (z : K) : f 1 (u.rep z) = 1 := by
      simp only [f,m.norm,η,ζ,t.normalized_rep,div_one]
    obtain ⟨d,hd⟩ := p.surjective (restrict π f law)
    have proj : q (s.rep x * d.val) = x := by
      rw [map_mul,s.proj,show q d.val = 1 from d.property,mul_one]
    refine ⟨_,proj,fun h => (hx h).elim,fun y g => ?_⟩
    rw [t.zeta_formula u s,proj,t.rho_section_mul,hd]
    change _ * f 1 (u.κ y g).val = _
    rw [← u.unique f law norm]
    exact mul_div_cancel _ _
  choose b hb using ex
  let v : Section q := ⟨b,fun x => (hb x).1,(hb 1).2.1 rfl⟩
  have he : t.η u v = m.η :=
    funext fun x => funext fun y => funext ((hb x).2.2 y)
  refine ⟨v,?_⟩
  cases m
  simp only [input] at eq he ⊢
  congr

include s p in
theorem realize (m : Input u ω) (d : π.ker → A)
    (hd : ∀ a b : π.ker, m.μ 1 a.val b.val / t.μ 1 a.val b.val = d a * d b / d (a*b)) :
    ∃ (r : Data π q ω θ) (v : Section q), Function.Bijective r.pairing ∧ r.input u v = m := by
  obtain ⟨z,hz⟩ := t.extend_ratio m.μ m.moduleLaw u d hd
  let r := t.changeModule m.μ m.moduleLaw z hz (fun b => m.constant (q b))
  have e : r.pairing = t.pairing := by
    apply MonoidHom.ext
    intro b
    apply MonoidHom.ext
    intro a
    change t.γ b.val 1 a.val * z (q b.val * 1) a.val / z 1 a.val = t.γ b.val 1 a.val
    rw [show q b.val = 1 from b.property,mul_one,mul_div_cancel_right]
  have pr : Function.Bijective r.pairing := e.symm ▸ p
  obtain ⟨v,hv⟩ := r.realize_eta u s pr m rfl
  exact ⟨r,v,pr,hv⟩

end Data

end CatLib.Naidu
