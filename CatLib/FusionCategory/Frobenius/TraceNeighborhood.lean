/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:10:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MaximalBasis
public import CatLib.FusionCategory.Frobenius.ProfiniteAction
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Uniform finite quotients for families of characters

Given totally bounded trace values and fixed rank, a bounded number of
ultrametric balls suffices to cover the translates of each character.
The character stabilizer modulo a radius therefore has bounded index.
No common integral model for the family is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter Topology

variable {P V K : Type} [Group P] [NormedField K] [IsUltrametricDist K]
  [AddCommGroup V] [Module ℂ V] {κ : ℂ →+* K} {ρ : Representation ℂ P V}
  {ε : ℝ}

private def residueKernel (f : P → K) (pos : 0 < ε) : Subgroup P where
  carrier := {x | ∀ t, dist (f (x*t)) (f t) ≤ ε}
  one_mem' t := by rw [one_mul,dist_self]; exact pos.le
  mul_mem' {x y} hx hy t := by
    rw [mul_assoc]
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le (hx _) (hy _))
  inv_mem' {x} hx t := by
    simpa only [mul_inv_cancel_left,dist_comm (f t)] using hx (x⁻¹*t)

private theorem residueKernel_normal {f : P → K} (pos : 0 < ε)
    (cyc : ∀ a b, f (a*b) = f (b*a)) : (residueKernel f pos).Normal := by
  constructor
  intro x hx g t
  rw [mul_assoc,mul_assoc,cyc g, mul_assoc x]
  have e : f (g⁻¹*t*g) = f t := by rw [cyc _ g,mul_inv_cancel_left]
  simpa only [e] using (show dist (f (x*(g⁻¹*t*g))) (f (g⁻¹*t*g)) ≤ ε from hx _)

private theorem residueKernel_mem {f : P → K} (pos : 0 < ε)
    (cyc : ∀ a b, f (a*b) = f (b*a)) {x y : P}
    (h : ∀ t, dist (f (x*t)) (f (y*t)) ≤ ε) :
    x⁻¹*y ∈ residueKernel f pos := by
  intro t
  have u := h (t*x⁻¹)
  rw [cyc x,mul_assoc,inv_mul_cancel,mul_one] at u
  rw [mul_assoc,cyc x⁻¹,mul_assoc,dist_comm]
  exact u

variable [TopologicalSpace P] [CompactSpace P] [FiniteDimensional ℂ V]

/-- Testing the difference of two translates takes at most the
square of the dimension many samples, uniformly for all translates. -/
theorem trace_samples (c : PlaceContinuous κ ρ) :
    ∃ (I : Type) (_ : Fintype I) (u : I → P), Fintype.card I ≤ finrank ℂ (End ℂ V) ∧
      ∀ (x y : P) (ε : ℝ), 0 ≤ ε →
        (∀ i, dist (κ (character ρ (x*u i))) (κ (character ρ (y*u i))) ≤ ε) →
        ∀ t, dist (κ (character ρ (x*t))) (κ (character ρ (y*t))) ≤ ε := by
  obtain ⟨I,d,u,le,h⟩ := c.sample
  refine ⟨I,d,u,le,fun x y r hr b => ?_⟩
  let f : Dual ℂ (End ℂ V) :=
    (LinearMap.trace ℂ V).comp (LinearMap.mulLeft ℂ (ρ x - ρ y))
  have eq : ∀ t, dist (κ (character ρ (x*t))) (κ (character ρ (y*t))) =
      ‖κ (f (ρ t))‖ := by
    intro t
    unfold character
    rw [dist_eq_norm,map_mul ρ,map_mul ρ,← map_sub κ,← map_sub,← sub_mul]
    rfl
  simp_rw [eq] at b ⊢
  exact h f r hr b

omit [CompactSpace P] in
private theorem samples_open [IsTopologicalGroup P]
    {I : Type} [Fintype I] {u : I → P} {f : P → K} (pos : 0 < ε)
    (c : Continuous f) (test : ∀ x y, (∀ i, dist (f (x*u i)) (f (y*u i)) ≤ ε) →
      ∀ t, dist (f (x*t)) (f (y*t)) ≤ ε) : IsOpen (residueKernel f pos : Set P) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have h : ∀ᶠ x in 𝓝 (1 : P), ∀ i, dist (f (x*u i)) (f (1*u i)) ≤ ε := by
    apply eventually_all.mpr
    intro i
    have ct : Continuous (fun x => dist (f (x*u i)) (f (1*u i))) :=
      (c.comp (continuous_id.mul continuous_const)).dist continuous_const
    exact (ct.continuousAt.eventually_lt (continuousAt_const (y := ε))
      (by simpa using pos)).mono fun _ h => h.le
  filter_upwards [h] with x hx
  intro z
  simpa only [one_mul] using test x 1 hx z

variable (V) in
/-- Uniform bound for the index of an open normal subgroup preserving
the trace on all cosets to a given precision. -/
theorem trace_stabilizers (κ : ℂ →+* K) {U : Set K} (b : TotallyBounded U)
    (pos : 0 < ε) :
    ∃ n : ℕ, ∀ {P : Type} [Group P] [TopologicalSpace P] [CompactSpace P]
      [IsTopologicalGroup P] (ρ : Representation ℂ P V), PlaceContinuous κ ρ →
      (∀ x, κ (character ρ x) ∈ U) → ∃ N : OpenNormalSubgroup P,
      Nat.card (P ⧸ N.toSubgroup) ≤ n ∧
      ∀ x, x ∈ N ↔ ∀ t, dist (κ (character ρ (x*t))) (κ (character ρ t)) ≤ ε := by
  classical
  obtain ⟨T,fin,cover⟩ := Metric.totallyBounded_iff.mp b ε pos
  let := fin.fintype
  refine ⟨(Fintype.card T + 1) ^ finrank ℂ (End ℂ V),?_⟩
  intro P _ _ _ _ τ c h
  let f := fun x => κ (character τ x)
  have cyc : ∀ x y, f (x*y) = f (y*x) := by
    intro x y
    unfold f character
    rw [map_mul τ,map_mul τ,LinearMap.trace_mul_comm]
  have ct : Continuous f := c (LinearMap.trace ℂ V)
  obtain ⟨I,_,u,d,s⟩ := trace_samples c
  let N := residueKernel f pos
  have op : IsOpen (N : Set P) := samples_open (u := u) pos ct fun x y => s x y ε pos.le
  refine ⟨⟨⟨N,op⟩,residueKernel_normal pos cyc⟩,?_,fun _ => Iff.rfl⟩
  have near : ∀ x, ∃ t : T, dist (f x) t.val ≤ ε := by
    intro x
    obtain ⟨t,ht,e⟩ := Set.mem_iUnion₂.mp (cover (h x))
    exact ⟨⟨t,ht⟩,(Metric.mem_ball.mp e).le⟩
  choose r hr using near
  let a : P ⧸ N → I → T := fun q i => r (q.out * u i)
  have inj : Function.Injective a := by
    intro q q' e
    have e' : (q.out : P ⧸ N) = (q'.out : P ⧸ N) := by
      apply QuotientGroup.eq.mpr
      apply residueKernel_mem pos cyc
      apply s _ _ ε pos.le
      intro i
      have ee : r (q.out * u i) = r (q'.out * u i) := congrFun e i
      apply (IsUltrametricDist.dist_triangle_max _ (r (q.out * u i)).val _).trans
      refine max_le (hr _) ?_
      rw [ee,dist_comm]
      exact hr _
    rwa [QuotientGroup.out_eq',QuotientGroup.out_eq'] at e'
  apply (Nat.card_le_card_of_injective a inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_fun]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) d)

variable (V) in
theorem trace_quotients (κ : ℂ →+* K) {U : Set K} (b : TotallyBounded U)
    (pos : 0 < ε) :
    ∃ n : ℕ, ∀ {P : Type} [Group P] [TopologicalSpace P] [CompactSpace P]
      [IsTopologicalGroup P] (ρ : Representation ℂ P V), PlaceContinuous κ ρ →
      (∀ x, κ (character ρ x) ∈ U) → ∃ N : OpenNormalSubgroup P,
      Nat.card (P ⧸ N.toSubgroup) ≤ n ∧
      ∀ x ∈ N, ∀ t, dist (κ (character ρ (x*t))) (κ (character ρ t)) ≤ ε := by
  obtain ⟨n,h⟩ := trace_stabilizers V κ b pos
  refine ⟨n,?_⟩
  intro P _ _ _ _ ρ c m
  obtain ⟨N,a,e⟩ := h ρ c m
  exact ⟨N,a,fun x => (e x).mp⟩

variable {Γ F : Type} [Group Γ] [Group.FG Γ] [Group F] [TopologicalSpace F]
  {s : Γ →* F}

private theorem uniform_kernel_card (d : DenseRange s) (m : ℕ) :
    ∀ᶠ x in 𝓝 (1 : F), ∀ (Q : Type) [Group Q] [TopologicalSpace Q]
      [DiscreteTopology Q] [Finite Q], Nat.card Q = m → ∀ f : F →ₜ* Q, f x = 1 := by
  let := (⊥ : TopologicalSpace (Equiv.Perm (Fin m)))
  have : DiscreteTopology (Equiv.Perm (Fin m)) := ⟨rfl⟩
  have := finite_continuous_hom s d (Equiv.Perm (Fin m))
  have ev : ∀ᶠ x in 𝓝 (1 : F), ∀ f : F →ₜ* Equiv.Perm (Fin m), f x = f 1 := by
    apply eventually_all.mpr
    intro f
    exact f.continuous.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds
      (isOpen_discrete ({f 1} : Set _)) (mem_singleton _))
  filter_upwards [ev] with x hx Q _ _ _ _ card f
  let t := (Finite.equivFinOfCardEq card).permCongrHom
  let g := t.toMonoidHom.comp (MulAction.toPermHom Q Q)
  have inj : Function.Injective g :=
    t.injective.comp (MulAction.toPerm_injective (α := Q) (β := Q))
  have cg : Continuous g := continuous_of_discreteTopology
  have he := hx ((⟨g,cg⟩ : Q →ₜ* Equiv.Perm (Fin m)).comp f)
  change g (f x) = g (f 1) at he
  exact (inj he).trans (map_one f)

theorem uniform_kernel (d : DenseRange s) (n : ℕ) :
    ∀ᶠ x in 𝓝 (1 : F), ∀ (Q : Type) [Group Q] [TopologicalSpace Q]
      [DiscreteTopology Q] [Finite Q], Nat.card Q ≤ n → ∀ f : F →ₜ* Q, f x = 1 := by
  filter_upwards [(eventually_all_finite (finite_Iic n)).mpr
    (fun m _ => uniform_kernel_card d m)] with x hx Q _ _ _ _ le f
  exact hx (Nat.card Q) le Q rfl f

variable (V) in
/-- One neighborhood works for all compact groups receiving the
finitely generated fiber and all systems with traces in the same
totally bounded set. -/
theorem uniform_fiber_traces (d : DenseRange s) (κ : ℂ →+* K) {U : Set K}
    (b : TotallyBounded U) (pos : 0 < ε) :
    ∀ᶠ x in 𝓝 (1 : F), ∀ {P : Type} [Group P] [TopologicalSpace P] [CompactSpace P]
      [IsTopologicalGroup P] (ρ : Representation ℂ P V), PlaceContinuous κ ρ →
      (∀ z, κ (character ρ z) ∈ U) → ∀ (j : F →ₜ* P) t,
      dist (κ (character ρ (j x*t))) (κ (character ρ t)) ≤ ε := by
  obtain ⟨n,h⟩ := trace_quotients V κ b pos
  filter_upwards [uniform_kernel d n] with x hx P _ _ _ _ τ c a j t
  obtain ⟨N,le,ker⟩ := h τ c a
  have : DiscreteTopology (P ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have : Finite (P ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  let f : P →ₜ* (P ⧸ N.toSubgroup) := ⟨QuotientGroup.mk' _,QuotientGroup.continuous_mk⟩
  exact ker (j x) ((QuotientGroup.eq_one_iff _).mp (hx _ le (f.comp j))) t

end CatLib.Frobenius.External.Companion
