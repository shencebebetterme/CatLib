/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:03:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightSource
public import CatLib.FusionCategory.Frobenius.RegularTwist

/-! # Lifting cocycles to a regular twist

Evaluation at the identity of a finite quotient gives a map to the
cohomology of the kernel. For a lift, use coset representatives on
the image and set all other coordinates to zero. The finite group may
be a quotient of the arithmetic group while the map used here only
sees the geometric subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set
variable {P B F V K : Type} [Group P] [TopologicalSpace P] [Group B] [TopologicalSpace B]
  [Group F] [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {s : P →* B} {f : B →* F} {α : Representation ℂ B V}

omit [Group B] [Group F] in
theorem continuous_of_proj [Finite F] [FiniteDimensional ℂ V]
    {w : B → F → V} (c : ∀ i, PlaceContinuous κ (fun g => w g i)) :
    PlaceContinuous κ w := by
  refine PlaceContinuous.of_tests
    (fun x : F × Dual ℂ V => x.2.comp (LinearMap.proj x.1)) ?_ (fun i => c _ i.2)
  intro v h
  funext i
  by_contra e
  obtain ⟨l,m⟩ := Projective.exists_dual_eq_one ℂ e
  exact zero_ne_one ((h (i,l)).symm.trans m)

structure KernelInclusion (s : P →* B) (f : B →* F) : Prop where
  cont : Continuous s
  inj : Function.Injective s
  ker : s.range = f.ker
  open_ker : IsOpen (f.ker : Set B)

namespace KernelInclusion

variable (h : KernelInclusion s f)

include h in
theorem kill (p : P) : f (s p) = 1 :=
  MonoidHom.mem_ker.mp (h.ker ▸ (show s p ∈ s.range from ⟨p,rfl⟩))

def evaluate (α : Representation ℂ B V) :
    CoefficientMap s (regularTwist f α) (pull α s) where
  cont := h.cont
  linear := LinearMap.proj 1
  equivariant p v := by
    change α (s p) (v (1 * f (s p))) = α (s p) (v 1)
    rw [h.kill,one_mul]

variable [IsTopologicalGroup B] [T2Space B] [CompactSpace P]

include h in
theorem sheets :
    ∃ (r : F → B) (m : F → B → P), r 1 = 1 ∧ (∀ i, Continuous (m i)) ∧
      ∀ i ∈ f.range, ∀ b, s (m i b) = r i * b * (r (i*f b))⁻¹ := by
  classical
  let r (i : F) : B := if i = 1 then 1 else if k : i ∈ f.range then k.choose else 1
  have e (i : F) (k : i ∈ f.range) : f (r i) = i := by
    by_cases a : i = 1
    · simp [r,a]
    simp only [r,ite_eq_right a,dite_eq_left k]
    exact k.choose_spec
  have ex (i : F) (b : B) : ∃ x, i ∈ f.range → s x = r i * b * (r (i*f b))⁻¹ := by
    by_cases k : i ∈ f.range
    · have m : r i * b * (r (i*f b))⁻¹ ∈ s.range := by
        rw [h.ker,MonoidHom.mem_ker,map_mul,map_mul,map_inv,e _ k,e _ (mul_mem k ⟨b,rfl⟩),
          mul_inv_cancel]
      obtain ⟨x,hx⟩ := m
      exact ⟨x,fun _ => hx⟩
    exact ⟨1,fun h => False.elim (k h)⟩
  choose u hu using ex
  let m (i : F) := if i ∈ f.range then u i else fun _ => 1
  have p (i : F) (k : i ∈ f.range) (g : B) : s (m i g) = r i * g * (r (i*f g))⁻¹ := by
    simp only [m,ite_eq_left k,hu i g k]
  refine ⟨r,m,by simp [r],?_,p⟩
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun g => x⁻¹ * g) ⁻¹' f.ker,h.open_ker.preimage (continuous_const.mul continuous_id),
      by simp,fun y hy => ?_⟩
    have k : f (x⁻¹*y) = 1 := hy
    rw [map_mul,map_inv,inv_mul_eq_one] at k
    exact k.symm
  intro i
  by_cases k : i ∈ f.range
  · rw [(h.cont.isClosedEmbedding h.inj).isInducing.continuous_iff]
    simp only [Function.comp_def,p i k]
    exact (continuous_const.mul continuous_id).mul
      (lc.comp (fun x => r (i*x))).continuous.inv
  simp only [m,ite_eq_right k]
  exact continuous_const

variable [Finite F] [FiniteDimensional ℂ V] {D : Set B} {S : Set P}

/-- On inertia the lift only evaluates conjugates. -/
theorem shapiro (inertia : ∀ g ∈ D, ∀ b, ∃ p ∈ S, s p = b*g*b⁻¹)
    (y : adicCocycles κ (pull α s)) (u : y ∈ vanishing κ (pull α s) S) :
    ∃ z ∈ vanishing κ (regularTwist f α) D, (h.evaluate α).cocycle κ z = y := by
  classical
  obtain ⟨r,m,e,c,p⟩ := h.sheets
  have mem (i : F) (b : B) : i*f b ∈ f.range ↔ i ∈ f.range :=
    mul_mem_cancel_right (show f b ∈ f.range from ⟨b,rfl⟩)
  have law' (g b : B) (i : F) (hi : i ∈ f.range) :
      m i (g*b) = m i g * m (i*f g) b := by
    apply h.inj
    rw [map_mul,p i hi,p i hi,p _ ((mem i g).mpr hi),map_mul,mul_assoc i]
    group
  let z (g : B) (i : F) :=
    if i ∈ f.range then α (r i)⁻¹ (eval (m i g) y) else 0
  have cont : PlaceContinuous κ z := by
    apply continuous_of_proj
    intro i
    by_cases k : i ∈ f.range
    · simp only [z,ite_eq_left k]
      exact ((adicCocycles.continuous y).comp (c i)).map _
    simp only [z,ite_eq_right k]
    exact .const 0
  have mul (g b : B) : z (g*b) = regularTwist f α g (z b) + z g := by
    funext i
    change z (g*b) i = α g (z b (i*f g)) + z g i
    by_cases hi : i ∈ f.range
    · simp only [z,ite_eq_left hi,ite_eq_left ((mem i g).mpr hi),law' _ _ _ hi,law,map_add]
      change α (r i)⁻¹ (α (s (m i g)) _) + _ = _
      rw [p _ hi,← End.mul_apply,← map_mul,mul_assoc (r i),inv_mul_cancel_left,map_mul,End.mul_apply]
    simp only [z,ite_eq_right hi,ite_eq_right (mt (mem i g).mp hi),map_zero,add_zero]
  let w : adicCocycles κ (regularTwist f α) :=
    ⟨⟨z,(groupCohomology.mem_cocycles₁_iff _).mpr mul⟩,cont⟩
  refine ⟨w,?_,?_⟩
  · intro g hg
    funext i
    change z g i = 0
    by_cases hi : i ∈ f.range
    · obtain ⟨a,ha,ea⟩ := inertia g hg (r i)
      obtain ⟨b,_,eb⟩ := inertia g hg 1
      rw [one_mul,inv_one,mul_one] at eb
      have k : f g = 1 := eb ▸ h.kill b
      have eq : m i g = a := h.inj (by rw [p _ hi,k,mul_one,ea])
      simp only [z,ite_eq_left hi,eq,u _ ha,map_zero]
    exact ite_eq_right hi
  apply adicCocycles.ext
  intro b
  change z (s b) 1 = eval b y
  have l : (1 : F) ∈ f.range := one_mem _
  have eq : m 1 (s b) = b := h.inj (by rw [p _ l,e,h.kill,one_mul,one_mul,e,inv_one,mul_one])
  simp only [z,ite_eq_left l,e,eq,inv_one,map_one,End.one_apply]

theorem shapiro_classes (α : Representation ℂ B V) (κ : ℂ →+* K)
    (inertia : ∀ g ∈ D, ∀ b, ∃ p ∈ S, s p = b*g*b⁻¹) :
    vanishingClasses κ (pull α s) S ≤
      (vanishingClasses κ (regularTwist f α) D).map ((h.evaluate α).first κ) := by
  rintro _ ⟨y,u,rfl⟩
  obtain ⟨z,m,e⟩ := h.shapiro inertia y u
  refine ⟨mkClass κ _ z,⟨z,m,rfl⟩,?_⟩
  rw [CoefficientMap.first_class,e]

end KernelInclusion

end CatLib.Frobenius.External.Companion
