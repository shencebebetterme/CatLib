/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:57:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectiveScalar
public import CatLib.FusionCategory.Frobenius.PositiveCharacter
public import CatLib.FusionCategory.Frobenius.AdjointTrace

/-! # Descent of rigidity and integrality through a deletion -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.StrandDescent
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {n m : ℕ} {w : Fin n → I} {u : Fin m → I}

open groupCohomology
structure Split (w : Fin n → I) (u : Fin m → I) where
  p : stabilizer w →* stabilizer u
  s : stabilizer u →* stabilizer w
  section_eq : ∀ g, p (s g) = g
  send_disk : ∀ g : stabilizer w, DiskTwist g.val →
    ∃ h : stabilizer u, DiskTwist h.val ∧ ∃ m : ℕ, p g = h^m

variable (r : Split w u) (ρ : Representation ℂ (stabilizer w) V)
    (sc : ∀ g, r.p g = 1 → Scalar (ρ g))
abbrev via : Representation ℂ (stabilizer u) V := ρ.comp r.s
local notation "σ" => via r ρ

include sc

theorem descend_simple (irr : ρ.IsIrreducible) : (σ).IsIrreducible := by
  have ne : (⊥ : Subrepresentation (σ)) ≠ ⊤ := by
    intro e
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    symm
    apply bot_unique
    intro v hv
    exact (show v ∈ (⊥ : Subrepresentation (σ)) by rw [e]; trivial)
  refine { exists_pair_ne := ⟨_,_,ne⟩,eq_bot_or_eq_top := ?_ }
  intro P
  let Q : Subrepresentation ρ := {
    toSubmodule := P.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      obtain ⟨a,e⟩ := sc (g*(r.s (r.p g))⁻¹) (by rw [map_mul,map_inv,r.section_eq,mul_inv_cancel])
      have eq : ρ g = a • ρ (r.s (r.p g)) := by
        nth_rw 1 [← inv_mul_cancel_right g (r.s (r.p g))]
        rw [map_mul,e,smul_mul_assoc,one_mul]
      rw [eq,LinearMap.smul_apply]
      exact P.toSubmodule.smul_mem _ (P.apply_mem_toSubmodule (r.p g) hv) }
  rcases eq_bot_or_eq_top Q with e|e
  · exact Or.inl (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊥ : Subrepresentation ρ) from by rw [e])
  exact Or.inr (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊤ : Subrepresentation ρ) from by rw [e])

theorem descend_rigid (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    Parabolic (twists (stabilizer u)) (Rep.of ((σ).linHom (σ))) := by
  have eq (g : stabilizer w) : ρ.linHom ρ g = (σ).linHom (σ) (r.p g) := by
    have t := (projective_one ρ).mpr (sc (g*(r.s (r.p g))⁻¹)
      (by rw [map_mul,map_inv,r.section_eq,mul_inv_cancel]))
    rw [map_mul,map_inv] at t
    have e : ρ.linHom ρ g = ρ.linHom ρ (r.s (r.p g)) :=
      congrArg Units.val (mul_inv_eq_one.mp t)
    rw [e]
    ext X v
    change ρ (r.s (r.p g)) (X (ρ (r.s (r.p g))⁻¹ v)) =
      ρ (r.s (r.p g)) (X (ρ (r.s (r.p g)⁻¹) v))
    rw [map_inv r.s]
  intro b hb
  let c : cocycles₁ (Rep.of (ρ.linHom ρ)) :=
    ⟨fun g => b (r.p g),(mem_cocycles₁_iff _).mpr fun g h => by
      change b (r.p (g*h)) = ρ.linHom ρ g (b (r.p h)) + b (r.p g)
      rw [map_mul,(mem_cocycles₁_iff b).mp b.2,eq]⟩
  have hc : H1π _ c = 0 := by
    apply rig c
    intro g hg
    obtain ⟨h,hh,m,e⟩ := r.send_disk g hg
    obtain ⟨X,hX⟩ := hb h hh
    refine ⟨X,?_⟩
    change b (r.p g) = ρ.linHom ρ g X - X
    rw [eq,e]
    exact TwistQuotient.power b h X hX m
  obtain ⟨X,hX⟩ := (H1π_eq_zero_iff c).mp hc
  refine (H1π_eq_zero_iff b).mpr ⟨X,?_⟩
  funext g
  have t : ρ.linHom ρ (r.s g) X - X = b (r.p (r.s g)) := congrFun hX (r.s g)
  rw [eq,r.section_eq] at t
  exact t

variable [FiniteDimensional ℂ V]

omit sc in
theorem model_of_stable_cover (s : stabilizer u →* stabilizer w)
    (cover : ∀ g : stabilizer w, endpointPerm n g.val = 1 → ∃ y, Scalar (ρ (g*(s y)⁻¹)))
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (model : StableSpan (ρ.comp s)) (dim : 0 < finrank ℂ V) : IntegralModel ρ := by
  apply (integralModel_iff_interval_traces ρ irr q).mpr
  intro l _ _ hl
  have det : IsIntegral ℤ (LinearMap.det (ρ l.prod)) := by
    clear * - l hl q
    induction l with
    | nil => rw [List.prod_nil,map_one,map_one]; exact isIntegral_one
    | cons g l ih =>
      rw [List.prod_cons,map_mul,map_mul]
      have h := q g (intervalGenerators_twist w (hl _ (List.mem_cons_self ..)))
      exact (integral_det_of_integral_spectrum _ (fun _ => h.integral)).mul
        (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
  let g := l.prod
  have pg : endpointPerm n g.val = 1 := by
    have gen : l.prod ∈ Subgroup.closure (intervalGenerators w) :=
      Subgroup.list_prod_mem _ fun x hx => Subgroup.subset_closure (hl x hx)
    exact (intervalGenerators_kernel w).ge gen
  obtain ⟨h,a,e⟩ := cover g pg
  have ia : IsIntegral ℤ a := by
    have d := det.mul (integral_det_of_integral_spectrum ((ρ.comp s) h⁻¹)
      (fun _ => model.integral _))
    change IsIntegral ℤ (LinearMap.det (ρ g) * LinearMap.det (ρ (s h⁻¹))) at d
    rw [map_inv,← map_mul,← map_mul,e,LinearMap.det_smul,map_one,mul_one] at d
    exact IsIntegral.of_pow dim d
  have a' : ρ g = a • (ρ.comp s) h := by
    rw [← inv_mul_cancel_right g (s h),map_mul,e,smul_mul_assoc,one_mul]
    rfl
  change IsIntegral ℤ (LinearMap.trace ℂ V (ρ g))
  rw [a',map_smul,smul_eq_mul]
  exact ia.mul (model.character _)

omit sc in
theorem model_of_cover (s : stabilizer u →* stabilizer w)
    (cover : ∀ g : stabilizer w, endpointPerm n g.val = 1 → ∃ y, Scalar (ρ (g*(s y)⁻¹)))
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (model : IntegralModel (ρ.comp s)) (dim : 0 < finrank ℂ V) : IntegralModel ρ := by
  exact model_of_stable_cover ρ s cover irr q model.stableSpan dim

theorem ascend (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (model : IntegralModel (σ)) (dim : 0 < finrank ℂ V) : IntegralModel ρ := by
  apply model_of_cover ρ r.s _ irr q model dim
  exact fun g _ => ⟨r.p g,sc _ (by rw [map_mul,map_inv,r.section_eq,mul_inv_cancel])⟩

end CatLib.Frobenius.External.StrandDescent
