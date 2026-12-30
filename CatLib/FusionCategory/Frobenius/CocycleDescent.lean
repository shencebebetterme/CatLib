/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:46:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicDifferential

/-! # Descent of a continuous cocycle through a quotient

The subgroup where a cocycle vanishes need not be normal. Its
intersection with the kernel of the quotient is normal, which lets
us check descent on inertia generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.adicCocycles
open Module Set
set_option backward.isDefEq.respectTransparency false

variable {B P V K : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {α : Representation ℂ B V} (s : P →* B)

omit [TopologicalSpace B] in
theorem vanish_of_generators {S : Set P}
    (kill : ∀ g ∈ S, s g = 1)
    (gen : (s.ker : Set P) ⊆ closure (Subgroup.normalClosure S : Set P))
    (z : adicCocycles κ (pull α s)) (h : ∀ g ∈ S, eval g z = 0) :
    ∀ g ∈ s.ker, eval g z = 0 := by
  let N : Subgroup P :=
    { carrier := {x | s x = 1 ∧ eval x z = 0}
      one_mem' := ⟨map_one _,eval_one z⟩
      mul_mem' := by
        rintro x y ⟨a,b⟩ ⟨c,d⟩
        exact ⟨by rw [map_mul,a,c,one_mul],by rw [law,b,d,map_zero,zero_add]⟩
      inv_mem' := by
        rintro x ⟨a,b⟩
        refine ⟨by rw [map_inv,a,inv_one],?_⟩
        have e := law z x⁻¹ x
        rwa [inv_mul_cancel,eval_one,b,map_zero,zero_add,eq_comm] at e }
  have : N.Normal := by
    constructor
    rintro x ⟨a,b⟩ y
    refine ⟨by rw [map_mul,map_mul,map_inv,a,mul_one,mul_inv_cancel],?_⟩
    have e : pull α s (y*x) = pull α s y := by
      change α (s (y*x)) = α (s y)
      rw [map_mul,a,mul_one]
    rw [law,e,law,b,map_zero,zero_add,← law,mul_inv_cancel,eval_one]
  have k : Subgroup.normalClosure S ≤ N :=
    Subgroup.normalClosure_le_normal (fun g hg => ⟨kill g hg,h g hg⟩)
  exact gen.trans (closure_minimal (fun g e => (k e).2)
    ((continuous z).closed_equal (.const 0)))

variable [CompactSpace P] [T2Space B]

theorem descend (c : Continuous s) (d : Function.Surjective s)
    (z : adicCocycles κ (pull α s)) (h : ∀ g ∈ s.ker, eval g z = 0) :
    ∃ w : adicCocycles κ α, ∀ g, eval (s g) w = eval g z := by
  obtain ⟨j,hj⟩ := d.hasRightInverse
  let u := fun b => eval (j b) z
  have eq (x : P) : u (s x) = eval x z := by
    have k := h (x⁻¹ * j (s x))
      (by rw [MonoidHom.mem_ker,map_mul,map_inv,hj _,inv_mul_cancel])
    have e := law z x (x⁻¹ * j (s x))
    rwa [mul_inv_cancel_left,k,map_zero,zero_add] at e
  have law' : ∀ g k, u (g*k) = α g (u k) + u g := by
    intro g k
    obtain ⟨x,rfl⟩ := d g
    obtain ⟨y,rfl⟩ := d k
    rw [← map_mul,eq,eq,eq]
    exact law z _ _
  have t : PlaceContinuous κ u := by
    intro f
    apply (c.isClosedMap.isQuotientMap c d).continuous_iff.mpr
    simp only [Function.comp_def,eq]
    exact continuous z f
  exact ⟨⟨⟨u,(groupCohomology.mem_cocycles₁_iff _).mpr law'⟩,t⟩,eq⟩

end CatLib.Frobenius.External.Companion.adicCocycles
