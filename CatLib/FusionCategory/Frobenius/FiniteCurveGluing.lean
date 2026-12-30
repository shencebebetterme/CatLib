/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:19:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceExtension
public import CatLib.FusionCategory.Frobenius.ForwardTraceField

/-! # Glue curve companions without a surjection of fundamental groups

For each finite quotient, take a curve whose image covers that quotient
and which passes through two specified point classes. One can adjust
the conjugators in that finite quotient. This gives a uniform trace
estimate on the tests. The extension agrees with the character on
each entire curve by density. The trace pairing then reconstructs
the representation from one irreducible restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A G K V : Type} [Group A] [TopologicalSpace A] [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [NormedField K]
  {ρ : Representation ℂ A V} {D : Set A} {κ : ℂ →+* K}
  {N : OpenNormalSubgroup A}

theorem FullMod.conj {i : G →* A} (h : FullMod N i) {a : G} {x : A} (e : IsConj (i a) x) :
    ∃ b, IsConj a b ∧ (QuotientGroup.mk' N.toSubgroup) (i b) =
      (QuotientGroup.mk' N.toSubgroup) x := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp e
  obtain ⟨y,hy⟩ := h u
  let m := QuotientGroup.mk' N.toSubgroup
  have k : m u = m (i y) := QuotientGroup.eq.mpr hy
  refine ⟨y*a*y⁻¹,isConj_iff.mpr ⟨y,rfl⟩,?_⟩
  change m (i _) = m _
  rw [map_mul i,map_mul i,map_inv,map_mul m,map_mul m,map_inv,← k,map_mul m,map_mul m,map_inv]

def Curve.ThroughClass (C : Curve D) (x : A) : Prop :=
  ∃ z ∈ C.points, IsConj (C.map z) x

def Curve.SimpleLift (C : Curve D) (κ : ℂ →+* K) (ρ : Representation ℂ A V) : Prop :=
  ∃ τ : Representation ℂ C.group V, PlaceContinuous κ τ ∧ τ.IsIrreducible ∧
    ∀ z ∈ C.points, character τ z = character ρ (C.map z)

omit [FiniteDimensional ℂ V] in
theorem Curve.SimpleLift.lift {C : Curve D} (h : C.SimpleLift κ ρ) : C.Lift κ ρ := by
  obtain ⟨τ,c,_,e⟩ := h
  exact ⟨τ,c,e⟩

structure FiniteCurveData (κ : ℂ →+* K) (D : Set A) (ρ : Representation ℂ A V) : Prop where
  dense : Dense D
  near : NearIdentity κ D ρ
  pairs : ∀ N : OpenNormalSubgroup A, CommonTests D fun x y => ∃ C : Curve D,
    FullMod N C.map ∧ C.ThroughClass x ∧ C.ThroughClass y ∧ C.Lift κ ρ
  simple : ∃ C : Curve D, C.SimpleLift κ ρ

namespace FiniteCurveData

variable (h : FiniteCurveData κ D ρ)

include h in
theorem uniform : CosetUniform D fun x => κ (character ρ x) := by
  intro ε pos
  obtain ⟨δ,p,estimate⟩ := uniform_coset_trace V κ (half_pos pos)
  obtain ⟨N,bd⟩ := h.near δ p
  have cmp (x y : A) (m : x⁻¹ * y ∈ N)
      (pair : ∃ C : Curve D, FullMod N C.map ∧ C.ThroughClass x ∧ C.ThroughClass y ∧ C.Lift κ ρ) :
      dist (κ (character ρ x)) (κ (character ρ y)) < ε/2 := by
    obtain ⟨C,u,⟨a,ha,ea⟩,⟨b,hb,eb⟩,τ,c,e⟩ := pair
    obtain ⟨a',ca,da⟩ := u.conj ea
    obtain ⟨b',cb,db⟩ := u.conj eb
    have k : a'⁻¹ * b' ∈ N.toSubgroup.comap C.map := by
      change C.map (a'⁻¹ * b') ∈ N.toSubgroup
      rw [map_mul,map_inv]
      exact QuotientGroup.eq.mp (da.trans ((QuotientGroup.eq.mpr m).trans db.symm))
    have r := estimate C.group (N.toSubgroup.comap C.map) τ c (Curve.near c e bd) a' _ k
    rw [mul_inv_cancel_left,← character_conj τ cb,← character_conj τ ca,
      e b hb,e a ha,character_conj ρ eb,character_conj ρ ea] at r
    rw [dist_comm,dist_eq_norm]
    exact r
  refine ⟨N,?_⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩ m
  obtain ⟨z,k,a,b⟩ := h.pairs N x hx y hy N
  have u : y⁻¹ * z ∈ N := by
    have v : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) ∈ N := N.mul_mem (N.inv_mem m) k
    simpa [mul_assoc] using v
  have w := cmp y z u b
  rw [dist_comm] at w
  exact lt_of_le_of_lt (dist_triangle _ (κ (character ρ z)) _)
    ((add_lt_add (cmp x z k a) w).trans_eq (add_halves ε))

include h in
omit [FiniteDimensional ℂ V] in
theorem restrictions {f : A → ℂ} (cont : Continuous (fun x => κ (f x)))
    (agree : ∀ x ∈ D, f x = character ρ x) (N : OpenNormalSubgroup A) :
    ∃ C : Curve D, FullMod N C.map ∧
      ∃ σ : Representation ℂ C.group V, ∀ g, f (C.map g) = character σ g := by
  obtain ⟨x,hx⟩ := h.dense.nonempty
  obtain ⟨_,C,u,_,_,τ,c,e⟩ := (h.pairs N).one x hx
  refine ⟨C,u,τ,fun g => κ.injective ?_⟩
  exact (isClosed_eq (cont.comp C.cont) (c (LinearMap.trace ℂ V))).closure_subset_iff.mpr
    (fun y hy => congrArg κ ((agree _ (C.test hy)).trans (e _ hy).symm)) (C.dense g)

variable [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

include h in
omit [FiniteDimensional ℂ V] in
theorem cyclic {f : A → ℂ} (cont : Continuous (fun x => κ (f x)))
    (agree : ∀ x ∈ D, f x = character ρ x) (x y : A) : f (x*y) = f (y*x) := by
  have : Nonempty (OpenNormalSubgroup A) := ⟨⟨⟨⊤,isOpen_univ⟩,inferInstance⟩⟩
  have approx (N : OpenNormalSubgroup A) : ∃ a b, x⁻¹*a ∈ N ∧ y⁻¹*b ∈ N ∧ f (a*b) = f (b*a) := by
    obtain ⟨C,u,τ,e⟩ := h.restrictions cont agree N
    obtain ⟨a,ha⟩ := u x
    obtain ⟨b,hb⟩ := u y
    refine ⟨C.map a,C.map b,ha,hb,?_⟩
    rw [← map_mul C.map,← map_mul C.map,e,e,character,character,map_mul τ,map_mul τ,
      LinearMap.trace_mul_comm]
  choose a b u v w using approx
  have ta := tendsto_mod u
  have tb := tendsto_mod v
  apply κ.injective
  exact tendsto_nhds_unique ((cont.tendsto _).comp (ta.mul tb))
    (((cont.tendsto _).comp (tb.mul ta)).congr' (.of_forall fun n => congrArg κ (w n).symm))

theorem glue {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}
    (d : FiniteCurveData ι.toRingHom D ρ) (E : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E] (field : ∀ x ∈ D, character ρ x ∈ E) :
    ∃ τ : Representation ℂ A V, PlaceContinuous ι.toRingHom τ ∧ τ.IsIrreducible ∧
      ∀ x ∈ D, character τ x = character ρ x := by
  obtain ⟨f,c,a⟩ := CosetUniform.adic ι _ d.dense E field d.uniform
  have r : TraceRankBound V f := by
    apply traceRankBound_of_quotients (κ := ι.toRingHom) c
    intro N
    obtain ⟨C,u,e⟩ := d.restrictions c a N
    exact ⟨C.group,inferInstance,C.map,u,e⟩
  obtain ⟨C,σ,t,ir,e⟩ := d.simple
  have eq (g) : f (C.map g) = character σ g := by
    apply ι.injective
    exact (isClosed_eq (c.comp C.cont) (t (LinearMap.trace ℂ V))).closure_subset_iff.mpr
      (fun y hy => congrArg ι ((a _ (C.test hy)).trans (e _ hy).symm)) (C.dense g)
  obtain ⟨τ,ct,hτ,restrict⟩ := r.reconstruct (κ := ι.toRingHom) (d.cyclic c a) c C.map ir eq
  exact ⟨τ,ct,irreducible_of_pull C.map (restrict.symm ▸ ir),
    fun x m => (congrFun hτ x).trans (a x m)⟩

theorem companion {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}
    (d : FiniteCurveData ι.toRingHom D ρ) (E : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E] (field : ∀ x ∈ D, character ρ x ∈ E)
    (pow : ∀ x ∈ D, ∀ n : ℕ, 0 < n → x^n ∈ D) (det : determinantFinite ρ) :
    ∃ τ : Representation ℂ A V, PlaceContinuous ι.toRingHom τ ∧ τ.IsIrreducible ∧
      determinantFinite τ ∧ ∀ x ∈ D, (ρ x).charpoly = (τ x).charpoly := by
  obtain ⟨τ,t,i,e⟩ := d.glue E field
  have agree (x) (hx : x ∈ D) : (ρ x).charpoly = (τ x).charpoly := by
    apply charpoly_of_powers
    intro n
    cases n with
    | zero => rw [pow_zero,pow_zero]
    | succ k =>
      rw [← map_pow,← map_pow]
      exact (e _ (pow x hx _ (Nat.succ_pos k))).symm
  exact ⟨τ,t,i,finite_det_of_charpoly d.dense t det agree,agree⟩

end FiniteCurveData

end CatLib.Frobenius.External.Companion
