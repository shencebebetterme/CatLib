/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:24:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformCosetTrace
public import CatLib.FusionCategory.Frobenius.AdicCohomology

/-! # From curves to the arithmetic group

This is the descent and gluing step of Drinfeld, *On a conjecture
of Deligne*, §§4.1–4.3. We use a uniform estimate for
traces on cosets. Two curves meeting at a common auxiliary test
suffice for the comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {A V K : Type} [Group A] [TopologicalSpace A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [NormedField K] {ι : ℂ →+* K} {D : Set A}
  {ρ : Representation ℂ A V}

/-- A curve with dense Frobenius tests mapping to the ambient tests.
The arithmetic group of the curve can also be its absolute Galois group. -/
structure Curve (D : Set A) where
  group : ProfiniteGrp
  map : group →* A
  cont : Continuous map
  points : Set group
  dense : Dense points
  test : MapsTo map points D

def NearIdentity (ι : ℂ →+* K) (D : Set A) (ρ : Representation ℂ A V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : OpenNormalSubgroup A,
    ∀ z ∈ D, z ∈ N → ‖ι (character ρ z) - ι (character ρ 1)‖ ≤ ε

/-- Only matching the character is required. For a closed point one
also tests Frobenius at all finite residue field extensions. -/
def Curve.Lift (C : Curve D) (ι : ℂ →+* K) (ρ : Representation ℂ A V) : Prop :=
  ∃ τ : Representation ℂ C.group V, PlaceContinuous ι τ ∧
    ∀ z ∈ C.points, character τ z = character ρ (C.map z)

/-- Join two given tests to a common third test in any prescribed
neighborhood of the first one. In applications the third test can
then be chosen to have sufficiently large degree. -/
def CommonTests (D : Set A) (R : A → A → Prop) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ N : OpenNormalSubgroup A,
    ∃ z, x⁻¹ * z ∈ N ∧ R x z ∧ R y z

variable {R T : A → A → Prop}

theorem CommonTests.of_pairs (h : ∀ x ∈ D, ∀ y ∈ D, R x y) : CommonTests D R := by
  intro x hx y hy N
  exact ⟨x,by rw [inv_mul_cancel]; exact N.one_mem,h x hx x hx,h y hy x hx⟩

theorem CommonTests.mono (h : CommonTests D R) (f : ∀ x y, R x y → T x y) :
    CommonTests D T := by
  intro x hx y hy N
  obtain ⟨z,hz,a,b⟩ := h x hx y hy N
  exact ⟨z,hz,f _ _ a,f _ _ b⟩

theorem CommonTests.one (h : CommonTests D R) (x) (hx : x ∈ D) : ∃ z, R x z := by
  obtain ⟨z,_,a,_⟩ := h x hx x hx ⟨⟨⊤,isOpen_univ⟩,inferInstance⟩
  exact ⟨z,a⟩

/-- Two tests on a common curve carrying a lift. -/
def LiftedPair (ι : ℂ →+* K) (D : Set A) (ρ : Representation ℂ A V) (x y : A) : Prop :=
  ∃ C : Curve D, x ∈ C.map '' C.points ∧ y ∈ C.map '' C.points ∧ C.Lift ι ρ

structure CurveData (ι : ℂ →+* K) (D : Set A) (ρ : Representation ℂ A V) : Prop where
  near : NearIdentity ι D ρ
  onto : ∃ C : Curve D, Function.Surjective C.map ∧ C.Lift ι ρ
  pairs : CommonTests D (LiftedPair ι D ρ)

namespace Curve

variable {C : Curve D} {τ : Representation ℂ C.group V}

omit [FiniteDimensional ℂ V] in
theorem near (cont : PlaceContinuous ι τ)
    (e : ∀ z ∈ C.points, character τ z = character ρ (C.map z))
    {N : OpenNormalSubgroup A} {ε : ℝ}
    (h : ∀ z ∈ D, z ∈ N → ‖ι (character ρ z) - ι (character ρ 1)‖ ≤ ε) :
    ∀ z ∈ N.toSubgroup.comap C.map, ‖ι (character τ z) - ι (character τ 1)‖ ≤ ε := by
  intro z hz
  have eq : character τ 1 = character ρ 1 := by rw [character,character,map_one τ,map_one ρ]
  have op : IsOpen (C.map ⁻¹' (N : Set A)) := N.isOpen.preimage C.cont
  refine closure_minimal (s := (C.map ⁻¹' (N : Set A)) ∩ C.points) ?_
    (isClosed_le ((cont (LinearMap.trace ℂ V)).sub continuous_const).norm continuous_const)
    (op.inter_closure (t := C.points) ⟨hz,C.dense z⟩)
  intro a ha
  change ‖ι (character τ a) - ι (character τ 1)‖ ≤ ε
  rw [eq,e a ha.2]
  exact h _ (C.test ha.2) ha.1

theorem kernel (c : PlaceContinuous ι τ)
    (e : ∀ z ∈ C.points, character τ z = character ρ (C.map z))
    (h : NearIdentity ι D ρ) (ss : τ.IsSemisimpleRepresentation) :
    C.map.ker ≤ τ.ker := by
  apply trivial_on_normal ss
  intro x hx
  apply ι.injective
  rw [← sub_eq_zero,← norm_le_zero_iff]
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨N,k⟩ := h ε pos
  rw [zero_add]
  exact near c e k x (show C.map x ∈ N.toSubgroup by rw [show C.map x = 1 from hx]; exact N.one_mem)

omit [FiniteDimensional ℂ V] in
/-- Descend a continuous representation through a compact quotient
when its kernel contains all the defining relations. -/
theorem factor {P : Type} [Group P] [TopologicalSpace P] [CompactSpace P]
    [T2Space A] (f : P →* A) (c : Continuous f) (s : Function.Surjective f)
    (π : Representation ℂ P V) (t : PlaceContinuous ι π) (k : f.ker ≤ π.ker) :
    ∃ σ : Representation ℂ A V, PlaceContinuous ι σ ∧ ∀ a, σ (f a) = π a := by
  obtain ⟨j,hj⟩ := s.hasRightInverse
  let u (a) := π (j a)
  have eq (a) : u (f a) = π a := by
    have e : π (j (f a) * a⁻¹) = 1 :=
      k (show j (f a) * a⁻¹ ∈ f.ker by rw [MonoidHom.mem_ker,map_mul,hj _,map_inv,mul_inv_cancel])
    rw [← one_mul (π a),← e,← map_mul,inv_mul_cancel_right]
  let σ : Representation ℂ A V := {
    toFun := u
    map_one' := by simpa only [map_one] using eq 1
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := s x
      obtain ⟨b,rfl⟩ := s y
      rw [← map_mul,eq,eq,eq,map_mul] }
  refine ⟨σ,fun g => ?_,eq⟩
  apply (c.isClosedMap.isQuotientMap c s).continuous_iff.mpr
  change Continuous (fun a => ι (g (u (f a))))
  simp_rw [eq]
  exact t g

omit [FiniteDimensional ℂ V] in
/-- For a quotient by inertia it suffices to check each inertia
subgroup separately. The same argument works for any generating set. -/
theorem factor_of_generators {P : Type} [Group P] [TopologicalSpace P] [CompactSpace P]
    [T2Space A] (f : P →* A) (c : Continuous f) (s : Function.Surjective f)
    (π : Representation ℂ P V) (t : PlaceContinuous ι π) {S : Set P}
    (gen : (f.ker : Set P) ⊆ closure (Subgroup.normalClosure S : Set P))
    (triv : ∀ g ∈ S, π g = 1) :
    ∃ σ : Representation ℂ A V, PlaceContinuous ι σ ∧ ∀ a, σ (f a) = π a := by
  apply factor f c s π t
  have z : IsClosed (π.ker : Set P) := t.closed_equal (PlaceContinuous.const 1)
  have k : Subgroup.normalClosure S ≤ π.ker :=
    Subgroup.normalClosure_le_normal (fun g h => triv g h)
  exact gen.trans (closure_minimal k z)

theorem descend [T2Space A] (surj : Function.Surjective C.map)
    (lift : C.Lift ι ρ) (h : NearIdentity ι D ρ) :
    ∃ τ : Representation ℂ A V, PlaceContinuous ι τ ∧
      ∀ a ∈ C.points, character τ (C.map a) = character ρ (C.map a) := by
  obtain ⟨σ,c,e⟩ := lift
  obtain ⟨π,ss,t,l⟩ := semisimple_character c
  have k := kernel (ρ := ρ) (C := C) t (fun a ha => (congrFun l a).trans (e a ha)) h ss
  obtain ⟨τ,ct,r⟩ := factor C.map C.cont surj π t k
  refine ⟨τ,ct,fun a ha => ?_⟩
  change LinearMap.trace ℂ V (τ (C.map a)) = _
  rw [r]
  exact (congrFun l a).trans (e a ha)

end Curve
namespace CurveData

omit [FiniteDimensional ℂ V] in
theorem dense (h : CurveData ι D ρ) : Dense D := by
  obtain ⟨C,u,_⟩ := h.onto
  exact (u.denseRange.dense_image C.cont C.dense).mono (mapsTo_iff_image_subset.mp C.test)

theorem uniform (h : CurveData ι D ρ) {ε : ℝ} (pos : 0 < ε) :
    ∃ N : OpenNormalSubgroup A, ∀ x ∈ D, ∀ y ∈ D, x⁻¹ * y ∈ N →
      ‖ι (character ρ y) - ι (character ρ x)‖ ≤ ε := by
  obtain ⟨δ,p,estimate⟩ := uniform_coset_trace V ι (half_pos pos)
  obtain ⟨N,bd⟩ := h.near δ p
  have compare (x y) (pair : LiftedPair ι D ρ x y) (m : x⁻¹ * y ∈ N) :
      ‖ι (character ρ y) - ι (character ρ x)‖ ≤ ε / 2 := by
    obtain ⟨C,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,τ,c,e⟩ := pair
    have k : a⁻¹ * b ∈ N.toSubgroup.comap C.map := by
      change C.map (a⁻¹ * b) ∈ N.toSubgroup
      rw [map_mul,map_inv]
      exact m
    have t := estimate C.group (N.toSubgroup.comap C.map) τ c (Curve.near c e bd) a _ k
    rw [mul_inv_cancel_left,e b hb,e a ha] at t
    exact t.le
  refine ⟨N,?_⟩
  intro x hx y hy m
  obtain ⟨z,k,a,b⟩ := h.pairs x hx y hy N
  have u : y⁻¹ * z ∈ N := by
    have v : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) ∈ N := N.mul_mem (N.inv_mem m) k
    simpa [mul_assoc] using v
  have s := compare y z b u
  rw [norm_sub_rev] at s
  have r := dist_triangle (ι (character ρ y)) (ι (character ρ z)) (ι (character ρ x))
  simp only [dist_eq_norm] at r
  exact r.trans ((add_le_add s (compare x z a k)).trans (le_of_eq (add_halves ε)))

/-- Descent and gluing of companions using only one- and two-point
tests on curves. -/
theorem glue [T2Space A] [IsTopologicalGroup A] (h : CurveData ι D ρ) :
    ∃ τ : Representation ℂ A V, PlaceContinuous ι τ ∧
      ∀ x ∈ D, character τ x = character ρ x := by
  obtain ⟨C,s,l⟩ := h.onto
  obtain ⟨τ,c,e⟩ := Curve.descend s l h.near
  refine ⟨τ,c,fun x hx => ?_⟩
  apply ι.injective
  rw [← sub_eq_zero,← norm_le_zero_iff]
  apply le_of_forall_pos_le_add
  intro ε pos
  rw [zero_add]
  obtain ⟨N,bd⟩ := h.uniform pos
  let U := (fun y => x⁻¹ * y) ⁻¹' (N : Set A)
  have op : IsOpen U := N.isOpen.preimage (continuous_const.mul continuous_id)
  have m : x ∈ U := show x⁻¹ * x ∈ N by rw [inv_mul_cancel]; exact N.one_mem
  have d := s.denseRange.dense_image C.cont C.dense
  refine closure_minimal (s := U ∩ C.map '' C.points) ?_
    (isClosed_le ((c (LinearMap.trace ℂ V)).sub continuous_const).norm continuous_const)
    (op.inter_closure (t := C.map '' C.points) ⟨m,d x⟩)
  rintro _ ⟨hu,a,ha,rfl⟩
  change ‖ι (character τ (C.map a)) - ι (character ρ x)‖ ≤ ε
  rw [e a ha]
  exact bd x hx _ (C.test ha) hu

end CurveData
end CatLib.Frobenius.External.Companion
