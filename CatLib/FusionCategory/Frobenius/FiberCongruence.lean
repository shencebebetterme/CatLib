/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:14:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurvePlaces
public import CatLib.FusionCategory.Frobenius.TraceNeighborhood
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Congruences for a projection with curve fibers

This is the group-theoretic step in Drinfeld, On a conjecture of
Deligne, §3. In a fiber, compare the point with the section above the
same base point. The needed congruence follows from finite generation,
a trace field and compatible systems on the individual fibers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter Topology

variable {A B F Γ V K : Type} [Group A] [TopologicalSpace A]
  [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group Γ] [Group.FG Γ] [AddCommGroup V] [Module ℂ V] [NormedField K]
  {ι : ℂ →+* K} {D : Set A} {T : Set B} {ρ : Representation ℂ A V}

/-- The trace congruence in neighborhood form. -/
theorem NearIdentity.eventually (h : NearIdentity ι D ρ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ x in 𝓝 (1 : A), x ∈ D → dist (ι (character ρ x)) (ι (character ρ 1)) ≤ ε := by
  obtain ⟨N,e⟩ := h ε pos
  filter_upwards [N.isOpen.mem_nhds N.one_mem] with x hx hd
  rw [dist_eq_norm]
  exact e x hd hx

variable [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

theorem NearIdentity.of_eventually
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 (1 : A),
      x ∈ D → dist (ι (character ρ x)) (ι (character ρ 1)) ≤ ε) : NearIdentity ι D ρ := by
  intro ε pos
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (h ε pos)
  obtain ⟨H,inc⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  refine ⟨H,fun x hd hx => ?_⟩
  rw [← dist_eq_norm]
  exact sub (inc hx) hd

/-- It suffices to control the traces on a cover whose image is open.
In particular this can be the subgroup preserving an ordering of the
strands. No irreducibility assumption on the restriction is used. -/
theorem NearIdentity.of_open (f : B →* A) (o : IsOpenMap f)
    (h : NearIdentity ι (f ⁻¹' D) (pull ρ f)) : NearIdentity ι D ρ := by
  apply of_eventually
  intro ε pos
  obtain ⟨N,e⟩ := h ε pos
  have one : (1 : A) ∈ f '' (N : Set B) := ⟨1,N.one_mem,map_one f⟩
  filter_upwards [(o _ N.isOpen).mem_nhds one] with x hx hd
  obtain ⟨y,hy,rfl⟩ := hx
  rw [dist_eq_norm]
  have u := e y hd hy
  change ‖ι (character ρ (f y)) - ι (character ρ (f 1))‖ ≤ ε at u
  rwa [map_one f] at u

/-- Start the induction with a single continuous system. -/
theorem NearIdentity.of_character {τ : Representation ℂ A V}
    (c : PlaceContinuous ι τ) (eq : ∀ x ∈ D, character τ x = character ρ x) :
    NearIdentity ι D ρ := by
  apply of_eventually
  intro ε pos
  have ct : Continuous (fun a => ι (character τ a)) := c (LinearMap.trace ℂ V)
  filter_upwards [ct.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ pos)] with x hx hd
  have e : character τ 1 = character ρ 1 := by rw [character,character,map_one τ,map_one ρ]
  rw [← eq x hd,← e]
  exact (Metric.mem_ball.mp hx).le

/-- At each point the test on the section and the original test
lift to the same curve. Their quotient is the image of the fiber
coordinate. The lift of the representation need only be given on
this curve. -/
def FiberLifts (ι : ℂ →+* K) (D : Set A) (ρ : Representation ℂ A V)
    (base : A → A) (coord : A → F) : Prop :=
  ∀ x ∈ D, ∃ (C : Curve D) (j : F →ₜ* C.group) (t : C.group),
    t ∈ C.points ∧ j (coord x)*t ∈ C.points ∧
    C.map t = base x ∧ C.map (j (coord x)*t) = x ∧ C.Lift ι ρ

theorem NearIdentity.of_fibers [FiniteDimensional ℂ V] [IsUltrametricDist K]
    {s : Γ →* F} (d : DenseRange s)
    (π : A →* B) (c : Continuous π) (tests : MapsTo π D T) (σ : B →* A)
    (base : NearIdentity ι T (pull ρ σ))
    (coord : A → F) (at_one : Tendsto coord (𝓝 1) (𝓝 1))
    (lifts : FiberLifts ι D ρ (σ ∘ π) coord)
    (precompact : TotallyBounded ((fun x => ι (character ρ x)) '' D)) :
    NearIdentity ι D ρ := by
  apply of_eventually
  intro ε pos
  have cp : Tendsto π (𝓝 1) (𝓝 1) := by simpa using c.tendsto 1
  have ht := uniform_fiber_traces V d ι precompact.closure pos
  filter_upwards [cp.eventually (base.eventually pos),at_one.eventually ht] with x hb hx hd
  obtain ⟨C,j,t,mt,mx,bt,bx,τ,cont,eq⟩ := lifts x hd
  have mem : ∀ z, ι (character τ z) ∈ closure ((fun a => ι (character ρ a)) '' D) := by
    have cc : Continuous (fun z => ι (character τ z)) := cont (LinearMap.trace ℂ V)
    intro z
    refine Set.MapsTo.closure (f := fun z => ι (character τ z)) ?_ cc (C.dense z)
    intro a ha
    exact ⟨C.map a,C.test ha,congrArg ι (eq a ha).symm⟩
  have e := hx τ cont mem j t
  rw [eq _ mx,bx,eq t mt,bt] at e
  apply (IsUltrametricDist.dist_triangle_max _ _ _).trans
  refine max_le e ?_
  have r := hb (tests hd)
  change dist (ι (character ρ (σ (π x)))) (ι (character ρ (σ 1))) ≤ ε at r
  rwa [map_one σ] at r

omit [IsTopologicalGroup A] [T2Space A] [TotallyDisconnectedSpace A] in
theorem integral_character [FiniteDimensional ℂ V] [IsUltrametricDist K]
    (c : PlaceContinuous ι ρ) (x : A) : ‖ι (character ρ x)‖ ≤ 1 := by
  obtain ⟨M,m,t,_⟩ := integral_matrices c
  rw [← t x,Matrix.trace]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    fun i _ => m x i i

omit [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] in
theorem FiberLifts.integral [FiniteDimensional ℂ V] [IsUltrametricDist K]
    {base : A → A} {coord : A → F} (h : FiberLifts ι D ρ base coord) :
    ∀ x ∈ D, ‖ι (character ρ x)‖ ≤ 1 := by
  intro x hx
  obtain ⟨C,j,t,_,m,_,e,τ,c,eq⟩ := h x hx
  have u := integral_character c (j (coord x)*t)
  rwa [eq _ m,e] at u

variable {ℓ : ℕ} [Fact ℓ.Prime] {i : ℂ ≃+* PadicAlgCl ℓ}

theorem local_trace_field (i : ℂ ≃+* PadicAlgCl ℓ)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      FiniteDimensional ℚ_[ℓ] L ∧ ∀ z ∈ E, i z ∈ L := by
  let e := finBasis ℚ E
  let f := i.toRingHom.comp E.val.toRingHom
  let Z := range fun j => f (e j)
  have : Finite Z := finite_range _
  let L := IntermediateField.adjoin ℚ_[ℓ] Z
  refine ⟨L,IntermediateField.finiteDimensional_adjoin fun z _ =>
    Algebra.IsIntegral.isIntegral z,fun z hz => ?_⟩
  change f ⟨z,hz⟩ ∈ L
  rw [← e.sum_repr ⟨z,hz⟩,map_sum]
  apply L.sum_mem
  intro j _
  rw [Rat.smul_def,map_mul,map_ratCast]
  exact L.mul_mem (SubfieldClass.ratCast_mem L _) (IntermediateField.subset_adjoin _ _ (mem_range_self j))

omit [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [TopologicalSpace A] in
theorem precompact_of_trace_field (i : ℂ ≃+* PadicAlgCl ℓ)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (field : ∀ x ∈ D, character ρ x ∈ E) (bd : ∀ x ∈ D, ‖i (character ρ x)‖ ≤ 1) :
    TotallyBounded ((fun x => i (character ρ x)) '' D) := by
  obtain ⟨L,_,hL⟩ := local_trace_field i E
  have : ProperSpace L := FiniteDimensional.proper ℚ_[ℓ] L
  have compact : IsCompact ((↑) '' Metric.closedBall (0 : L) 1 : Set (PadicAlgCl ℓ)) :=
    (isCompact_closedBall _ _).image continuous_subtype_val
  apply compact.totallyBounded.subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟨_,hL _ (field x hx)⟩,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact bd x hx

theorem NearIdentity.of_trace_field [FiniteDimensional ℂ V]
    {s : Γ →* F} (d : DenseRange s)
    (π : A →* B) (c : Continuous π) (tests : MapsTo π D T) (σ : B →* A)
    (base : NearIdentity i.toRingHom T (pull ρ σ))
    (coord : A → F) (at_one : Tendsto coord (𝓝 1) (𝓝 1))
    (lifts : FiberLifts i.toRingHom D ρ (σ ∘ π) coord)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (field : ∀ x ∈ D, character ρ x ∈ E) : NearIdentity i.toRingHom D ρ :=
  of_fibers d π c tests σ base coord at_one lifts
    (precompact_of_trace_field i E field lifts.integral)

end CatLib.Frobenius.External.Companion
