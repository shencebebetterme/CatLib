/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:04:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfileStabilizer
public import CatLib.FusionCategory.Frobenius.ActiveIntervals

/-! # When the only inactive mark is infinity

The pure projective action is covered by the subgroup on the first
n−1 strands. Its new outside mark is active. Thus the rank-three
argument on the smaller polygon needs no descent of rigidity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Profile
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Disk.Mask
  RankOneUpdate OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {n k : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

abbrev restrict (h : k ≤ n) : Representation ℂ (stabilizer (colors h w)) V :=
  ρ.comp (sectionMap h w)

theorem restrict_edge (h : k ≤ n) {x y : ℕ} (a : x ≤ k) (b : y ≤ k) :
    edge (restrict ρ h) x y = edge ρ x y := by
  unfold edge
  have e : ∀ g, projectiveAction (restrict ρ h) g =
      projectiveAction ρ (sectionMap h w g) := by
    intro g
    apply Units.ext
    apply LinearMap.ext
    intro X
    change ρ (sectionMap h w g) * (X * ρ (sectionMap h w g⁻¹)) =
      ρ (sectionMap h w g) * (X * ρ (sectionMap h w g)⁻¹)
    rw [map_inv]
  rw [e,insert_arc h a b]

theorem restrict_quasi (h : k ≤ n) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (g : stabilizer (colors h w)) (hg : g ∈ twists (stabilizer (colors h w))) :
    QuasiUnipotent (restrict ρ h) g := by
  obtain ⟨m,hm,t⟩ := q (sectionMap h w g) (put_disk h (show DiskTwist g.val from hg))
  refine ⟨m,hm,?_⟩
  change IsNilpotent (ρ (sectionMap h w (g^m)) - 1)
  rw [map_pow]
  exact t

variable (h : k ≤ n)
    (cover : ∀ g : stabilizer w, endpointPerm n g.val = 1 →
      ∃ y, Scalar (ρ (g*(sectionMap h w y)⁻¹)))

include cover in
private theorem lift (g : Pure w) : ∃ y a, a ≠ (0 : ℂ) ∧
    ordered ρ g = a • restrict ρ h y := by
  obtain ⟨y,a,e⟩ := cover g.val g.property
  by_cases z : a = 0
  · have eq : ρ g.val = 0 := by
      rw [← inv_mul_cancel_right g.val (sectionMap h w y),map_mul,e,z,zero_smul,zero_mul]
    have one : (1 : End ℂ V) = 0 := by
      rw [← map_one ρ,← mul_inv_cancel g.val,map_mul,eq,zero_mul]
    exact ⟨1,1,one_ne_zero,by rw [one_smul,map_one,one]; exact eq⟩
  refine ⟨y,a,z,?_⟩
  change ρ g.val = a • ρ (sectionMap h w y)
  nth_rw 1 [← inv_mul_cancel_right g.val (sectionMap h w y)]
  rw [map_mul,e,smul_mul_assoc,one_mul]

include cover in
theorem restrict_simple (irr : (ordered ρ).IsIrreducible) : (restrict ρ h).IsIrreducible := by
  have ne : (⊥ : Subrepresentation (restrict ρ h)) ≠ ⊤ := by
    intro e
    apply (bot_ne_top : (⊥ : Subrepresentation (ordered ρ)) ≠ ⊤)
    symm
    apply bot_unique
    intro x _
    exact (show x ∈ (⊥ : Subrepresentation (restrict ρ h)) by rw [e]; trivial)
  refine { exists_pair_ne := ⟨_,_,ne⟩,eq_bot_or_eq_top := ?_ }
  intro P
  let Q : Subrepresentation (ordered ρ) := {
    toSubmodule := P.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      obtain ⟨y,a,_,e⟩ := lift ρ h cover g
      rw [e,LinearMap.smul_apply]
      exact P.toSubmodule.smul_mem _ (P.apply_mem_toSubmodule y hv) }
  rcases eq_bot_or_eq_top Q with e|e
  · exact .inl (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊥ : Subrepresentation (ordered ρ))
      from by rw [e])
  exact .inr (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊤ : Subrepresentation (ordered ρ))
    from by rw [e])

include cover in
theorem restrict_infinite (inf : ¬ FiniteLineOrbit ρ) : ¬ FiniteLineOrbit (restrict ρ h) := by
  rintro ⟨v,nz,fin⟩
  apply inf
  apply finite_line_of_kernel ρ (perm w)
  refine ⟨v,nz,fin.subset ?_⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨y,a,ne,e⟩ := lift ρ h cover g
  refine ⟨y,?_⟩
  change (Submodule.span ℂ {v}).map (restrict ρ h y) =
    (Submodule.span ℂ {v}).map (ordered ρ g)
  rw [e,Submodule.map_span,Submodule.map_span,Set.image_singleton,Set.image_singleton,
    LinearMap.smul_apply,Submodule.span_singleton_eq_span_singleton]
  exact ⟨Units.mk0 a ne,rfl⟩

end CatLib.Frobenius.External.Profile
