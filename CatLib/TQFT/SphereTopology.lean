module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Subpath
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Simple connectivity via two open charts

Following the two-set case of van Kampen's theorem (Hatcher, *Algebraic
Topology*, §1.2), choose paths from a common basepoint into each open chart.
When the endpoint is in the overlap, choose the entire path there. A finite
subdivision of any path then contracts it one chart at a time. Two
stereographic charts give the result for `Sⁿ` with `2 ≤ n`.
-/

@[expose] public section
namespace CatLib.TQFT
open Set Metric
open scoped unitInterval

section Cover

variable {X : Type*} [TopologicalSpace X]

/-- Paths with the same endpoints in a simply connected set `U` are
homotopic in the ambient space. -/
theorem paths_homotopic_of_range_subset {U : Set X} (hu : IsSimplyConnected U)
    {x y : X} {p q : Path x y} (hp : range p ⊆ U) (hq : range q ⊆ U) :
    p.Homotopic q := by
  let := hu.simplyConnectedSpace
  have hx : x ∈ U := hp ⟨0, p.source⟩
  have hy : y ∈ U := hp ⟨1, p.target⟩
  let lift (r : Path x y) (hr : range r ⊆ U) : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨r t, hr ⟨t, rfl⟩⟩
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨Subtype.val, continuous_subtype_val⟩

/-- For a family `r x : Path b x`, the identity `r x ⬝ p ∼ r y` for paths
`p : Path x y` can be tested on any open cover. -/
theorem homotopic_trans_of_open_cover {ι : Type*} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    {b : X} (r : ∀ x, Path b x)
    (localPath : ∀ i {x y} (p : Path x y), range p ⊆ U i →
       ((r x).trans p).Homotopic (r y))
    {x y : X} (p : Path x y) : ((r x).trans p).Homotopic (r y) := by
  obtain ⟨t, t₀, mono, ⟨N, hN⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' U i)
      (fun i => (ho i).preimage p.continuous)
      (fun s _ => mem_iUnion.mpr (hc (p s)))
  have step (m : ℕ) : ((r (p 0)).trans (p.subpath 0 (t m))).Homotopic (r (p (t m))) := by
    induction m with
    | zero =>
      rw [t₀, Path.subpath_self]
      exact Path.Homotopic.trans_refl _
    | succ m ih =>
      obtain ⟨i, hi⟩ := sub m
      have hs : range (p.subpath (t m) (t (m+1))) ⊆ U i := by
        rw [Path.range_subpath_of_le _ _ _ (mono (Nat.le_succ m))]
        exact image_subset_iff.mpr hi
      exact ((Path.Homotopic.refl _).hcomp
        (show (p.subpath 0 (t (m+1))).Homotopic _ from
          ⟨(Path.Homotopy.subpathTransSubpath p 0 (t m) (t (m+1))).symm⟩)).trans
        ((Path.Homotopic.trans_assoc _ _ _).symm.trans
          ((ih.hcomp (.refl _)).trans (localPath i _ hs)))
  have aux {x' y' : X} (hx : x' = x) (hy : y' = y) :
      ((r x').trans (p.cast hx hy)).Homotopic (r y') →
        ((r x).trans p).Homotopic (r y) := by
    subst x' y'
    exact id
  have h := step N
  rw [hN N le_rfl, Path.subpath_zero_one] at h
  exact aux p.source p.target h

/-- Two open simply connected sets with path-connected intersection
give a simply connected space when `U ∪ V = univ`. -/
theorem simplyConnectedSpace_of_two_open {U V : Set X} (ou : IsOpen U) (ov : IsOpen V)
    (u : IsSimplyConnected U) (v : IsSimplyConnected V)
    (overlap : IsPathConnected (U ∩ V)) (cover : U ∪ V = univ) :
    SimplyConnectedSpace X := by
  obtain ⟨b, bu, bv⟩ := overlap.nonempty
  have leg (x : X) : ∃ r : Path b x, (x ∈ U → range r ⊆ U) ∧ (x ∈ V → range r ⊆ V) := by
    by_cases xu : x ∈ U
    · by_cases xv : x ∈ V
      · obtain ⟨r, hr⟩ := overlap.joinedIn b ⟨bu, bv⟩ x ⟨xu, xv⟩
        exact ⟨r, fun _ => range_subset_iff.mpr fun t => (hr t).1,
          fun _ => range_subset_iff.mpr fun t => (hr t).2⟩
      · obtain ⟨r, hr⟩ := u.isPathConnected.joinedIn b bu x xu
        exact ⟨r, fun _ => range_subset_iff.mpr hr, fun h => (xv h).elim⟩
    · have xv : x ∈ V := (show x ∈ U ∪ V by rw [cover]; trivial).resolve_left xu
      obtain ⟨r, hr⟩ := v.isPathConnected.joinedIn b bv x xv
      exact ⟨r, fun h => (xu h).elim, fun _ => range_subset_iff.mpr hr⟩
  choose r hr using leg
  let c : Bool → Set X := fun i => if i then U else V
  have ho (i : Bool) : IsOpen (c i) := by cases i; exact ov; exact ou
  have hc (x : X) : ∃ i, x ∈ c i := by
    rcases (show x ∈ U ∪ V by rw [cover]; trivial) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hs (i : Bool) : IsSimplyConnected (c i) := by cases i; exact v; exact u
  have hr' (i : Bool) (x : X) : x ∈ c i → range (r x) ⊆ c i := by
    cases i; exact (hr x).2; exact (hr x).1
  have localPath (i : Bool) {x y} (p : Path x y) (hp : range p ⊆ c i) :
      ((r x).trans p).Homotopic (r y) := by
    apply paths_homotopic_of_range_subset (hs i) _ (hr' i y (hp ⟨1, p.target⟩))
    rw [Path.trans_range]
    exact union_subset (hr' i x (hp ⟨0, p.source⟩)) hp
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨pathConnectedSpace_iff_univ.mpr (cover ▸
    u.isPathConnected.union v.isPathConnected overlap.nonempty), ?_⟩
  intro x p
  have h := homotopic_trans_of_open_cover c ho hc r localPath p
  exact (Path.Homotopic.refl_trans p).symm.trans
    ((((Path.Homotopic.symm_trans (r x)).symm.hcomp (.refl p)).trans
      (Path.Homotopic.trans_assoc _ _ _)).trans
      (((Path.Homotopic.refl _).hcomp h).trans (Path.Homotopic.symm_trans (r x))))

/-- If every puncture `X ∖ {p}` is homeomorphic to the same simply connected
space `Y` and each `Y ∖ {y}` is path connected, then `X` is simply connected. -/
theorem simplyConnectedSpace_of_punctured [T1Space X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (chart : ∀ p : X, ({p}ᶜ : Set X) ≃ₜ Y)
    (h : ∀ y : Y, IsPathConnected ({y}ᶜ : Set Y)) : SimplyConnectedSpace X := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  let q := (chart p).symm y
  have hv (x : X) : IsSimplyConnected ({x}ᶜ : Set X) :=
    (chart x).toHomotopyEquiv.simplyConnectedSpace
  refine simplyConnectedSpace_of_two_open isOpen_compl_singleton isOpen_compl_singleton
    (hv p) (hv q.val) ?_ ?_
  · have hp : IsPathConnected ({q}ᶜ : Set ({p}ᶜ : Set X)) := by
      rw [← (chart p).isPathConnected_image, (chart p).image_compl, image_singleton]
      exact h _
    have him : Subtype.val '' ({q}ᶜ : Set ({p}ᶜ : Set X)) = {p}ᶜ ∩ {q.val}ᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, fun e => hy (Subtype.ext e)⟩
      · rintro ⟨xp, xq⟩
        exact ⟨⟨x, xp⟩, fun e => xq (congrArg Subtype.val e), rfl⟩
    rw [← him]
    exact hp.image continuous_subtype_val
  · exact eq_univ_of_forall fun x => by
      by_cases e : x = q.val
      · exact Or.inl (e.symm ▸ q.property)
      · exact Or.inr e

end Cover

/-- Stereographic projection gives a homeomorphism `Sⁿ ∖ {p} ≃ₜ ℝⁿ` for a
unit sphere in any real inner product space with dimension `n + 1`. -/
noncomputable def puncturedSphereChart {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] (p : sphere (0 : E) 1) :
    ({p}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (Homeomorph.setCongr (stereographic'_source (n := n) p).symm).trans
    ((stereographic' n p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := n) p)).trans (Homeomorph.Set.univ _)))

/-- The unit sphere in a real inner product space `E` with `3 ≤ finrank ℝ E`
is simply connected. The overlap of the charts is a punctured Euclidean space. -/
theorem simplyConnectedSpace_unitSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h : 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  let n := Module.finrank ℝ E - 1
  have hn : 1 < n := by unfold n; omega
  have : Fact (Module.finrank ℝ E = n + 1) := ⟨by unfold n; omega⟩
  have : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ E)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  refine simplyConnectedSpace_of_punctured (puncturedSphereChart n)
    (isPathConnected_compl_singleton_of_one_lt_rank ?_)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hn

/-- Every sphere `Sⁿ⁺²` is simply connected. The cases `n = 0,1` give the
ordinary two-sphere and three-sphere. -/
theorem simplyConnectedSpace_sphere (n : ℕ) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
  simplyConnectedSpace_unitSphere (by rw [finrank_euclideanSpace_fin]; omega)

end CatLib.TQFT
