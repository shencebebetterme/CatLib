/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:35:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicUnitRoots
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import CatLib.FusionCategory.Frobenius.CurveCompanions

/-! # Reduction to Frobenius roots for global function fields

The fields and matrices in RootTransfer follow the Galois side in
AnabelianGeometry/Foundations/Statements/PurityGLn/GaloisSide.lean
of constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). We index by places and take geometric
Frobenius, the inverse of the element in gln's FrobAt.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Matrix

variable {A Γ G B V : Type} [Group A] [Group Γ] [Group G] [Group B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/-- Complex weight zero at the given arithmetic element. -/
def PureAt (ρ : Representation ℂ A V) (x : A) : Prop :=
  ∀ z ∈ (ρ x).charpoly.roots, ‖z‖ = 1

/-- Weight zero for every complex embedding of the coefficient field. -/
def AbsolutelyPureAt (ρ : Representation ℂ A V) (x : A) : Prop :=
  ∀ z ∈ (ρ x).charpoly.roots, ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ‖σ z‖ = 1

theorem AbsolutelyPureAt.pureAt {ρ : Representation ℂ A V} {x : A}
    (h : AbsolutelyPureAt ρ x) : PureAt ρ x :=
  fun z hz => h z hz 1

theorem AbsolutelyPureAt.pow {ρ : Representation ℂ A V} {x : A}
    (h : AbsolutelyPureAt ρ x) {n : ℕ} (hn : 0 < n) : AbsolutelyPureAt ρ (x^n) := by
  intro z hz σ
  rw [map_pow,Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.mem_spectrum_iff_isRoot_charpoly,spectrum.map_pow_of_pos _ hn] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  rw [End.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero] at hw
  rw [map_pow,norm_pow,h w hw σ,one_pow]

theorem PureAt.pow {ρ : Representation ℂ A V} {x : A} (h : PureAt ρ x)
    {n : ℕ} (hn : 0 < n) : PureAt ρ (x^n) := by
  intro z hz
  rw [map_pow,Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.mem_spectrum_iff_isRoot_charpoly,spectrum.map_pow_of_pos _ hn] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  rw [End.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero] at hw
  rw [norm_pow,h w hw,one_pow]

/-- Inertia and geometric Frobenius at all prolongations of a place. -/
structure Places (Γ : Type) where
  Place : Type
  inertia : Place → Set Γ
  frobenius : Place → Set Γ

namespace Places

variable (T : Places Γ)

def Unramified (f : Γ →* A) (v : T.Place) := ∀ g ∈ T.inertia v, f g = 1

def ramified (f : Γ →* A) := {v | ¬ T.Unramified f v}

variable [TopologicalSpace Γ]

/-- Function-field companion statement in coordinates. -/
def RootTransfer (T : Places Γ) (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (e : PadicAlgCl p →+* PadicAlgCl ℓ)
    (M : Γ →* GL (Fin d) (PadicAlgCl p)), Continuous (fun g => (M g).val) →
    (∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, (M g).val i j ∈ E) →
    (T.ramified M).Finite →
    Submodule.span (PadicAlgCl p) (range fun g => (M g).val) = ⊤ →
    IsOfFinOrder (GeneralLinearGroup.det.comp M) →
    ∃ N : Γ →* GL (Fin d) (PadicAlgCl ℓ), Continuous (fun g => (N g).val) ∧
      ∀ v, T.Unramified M v → ∀ g ∈ T.frobenius v,
        (N g).val.charpoly.roots = (M g).val.charpoly.roots.map e ∧
        ∀ io : PadicAlgCl p →+* ℂ, ∀ z ∈ (M g).val.charpoly.roots, ‖io z‖ = 1

omit [TopologicalSpace Γ] in
theorem unramified_matrices {f : Γ →* A} {v : T.Place} (u : T.Unramified f v)
    (κ : ℂ ≃+* PadicAlgCl p) (ρ : Representation ℂ A V) :
    T.Unramified (adicMatrices κ (pull ρ f)) v := by
  intro g hg
  apply Units.ext
  change matrixPlace V κ (ρ (f g)) = 1
  rw [u g hg,map_one ρ,map_one]

end Places

variable [TopologicalSpace A] {D : Set A} [TopologicalSpace B] {φ : B ≃ₜ* B}
  {A' : ArithmeticAction φ} {D' : Set A'.Total}

/-- The structural map of the curve is unramified outside finitely
many places and its tests are positive powers of geometric Frobenius. -/
structure Curve.FunctionField (C : Curve D) (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] where
  places : Places C.group
  finite : (places.ramified C.map).Finite
  points : ∀ a ∈ C.points, ∃ v, places.Unramified C.map v ∧
    ∃ g ∈ places.frobenius v, ∃ m : ℕ, 0 < m ∧ g^m = a
  transfer : places.RootTransfer p ℓ

theorem Curve.FunctionField.polynomials [Group.FG G] {s : G →* B} (d : DenseRange s)
    {C : Curve D'} (F : C.FunctionField p ℓ) (surj : Function.Surjective C.map)
    {κ : ℂ ≃+* PadicAlgCl p} (ι : ℂ ≃+* PadicAlgCl ℓ)
    {ρ : Representation ℂ A'.Total V} (c : PlaceContinuous κ.toRingHom ρ)
    (ir : ρ.IsIrreducible) (det : determinantFinite ρ) :
    (∃ τ : Representation ℂ C.group V, PlaceContinuous ι.toRingHom τ ∧
      ∀ a ∈ C.points, (ρ (C.map a)).charpoly = (τ a).charpoly) ∧
    ∀ a ∈ C.points, AbsolutelyPureAt ρ (C.map a) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A'.Total) ρ.asModule
  let M := adicMatrices κ (pull ρ C.map)
  have ram : (F.places.ramified M).Finite := F.finite.subset fun v hv e =>
    hv (F.places.unramified_matrices e κ ρ)
  obtain ⟨N,cont,h⟩ := F.transfer _ (finrank_pos (R := ℂ) (M := V))
    (κ.symm.trans ι).toRingHom M
    (adicMatrices.cont (κ := κ) (ρ := pull ρ C.map) (c.comp C.cont))
    (A'.curve_coefficients d c C.map) ram
    (adicMatrices.span κ (irreducible_pull_dense c surj.denseRange ir))
    (adicMatrices.det_order κ (det.pull C.map))
  obtain ⟨τ,t,l⟩ := representation_of_matrices (V := V) ι N cont
  refine ⟨⟨τ,t,fun a ha => ?_⟩,fun a ha => ?_⟩
  · obtain ⟨v,u,g,hg,m,_,rfl⟩ := F.points a ha
    have eq := (h v (F.places.unramified_matrices u κ ρ) g hg).1
    rw [← l g] at eq
    have poly := matrixPlace.compare_roots κ ι (ρ (C.map g)) (τ g) eq
    rw [map_pow C.map,map_pow ρ,map_pow τ]
    apply charpoly_of_powers
    intro n
    rw [← pow_mul,← pow_mul]
    exact powers_of_charpoly poly (m*n)
  obtain ⟨v,u,g,hg,m,hm,rfl⟩ := F.points a ha
  rw [map_pow C.map]
  apply AbsolutelyPureAt.pow _ hm
  intro z hz σ
  have pure := (h v (F.places.unramified_matrices u κ ρ) g hg).2
    (σ.toRingHom.comp κ.symm.toRingHom) (κ z)
  change κ z ∈ (M g).val.charpoly.roots → ‖σ (κ.symm (κ z))‖ = 1 at pure
  rw [RingEquiv.symm_apply_apply] at pure
  apply pure
  change κ z ∈ (matrixPlace V κ (ρ (C.map g))).charpoly.roots
  rw [matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map]
  exact Multiset.mem_map.mpr ⟨z,hz,rfl⟩

theorem Curve.FunctionField.absolute [Group.FG G] {s : G →* B} (d : DenseRange s)
    {C : Curve D'} (F : C.FunctionField p ℓ) (surj : Function.Surjective C.map)
    {κ : ℂ ≃+* PadicAlgCl p} (ι : ℂ ≃+* PadicAlgCl ℓ)
    {ρ : Representation ℂ A'.Total V} (c : PlaceContinuous κ.toRingHom ρ)
    (ir : ρ.IsIrreducible) (det : determinantFinite ρ) :
    C.Lift ι.toRingHom ρ ∧ ∀ a ∈ C.points, AbsolutelyPureAt ρ (C.map a) := by
  obtain ⟨⟨τ,t,l⟩,u⟩ := F.polynomials d surj ι c ir det
  refine ⟨⟨τ,t,fun a ha => ?_⟩,u⟩
  simpa only [character,pow_one] using (powers_of_charpoly (l a ha) 1).symm

theorem Curve.FunctionField.lift [Group.FG G] {s : G →* B} (d : DenseRange s)
    {C : Curve D'} (F : C.FunctionField p ℓ) (surj : Function.Surjective C.map)
    {κ : ℂ ≃+* PadicAlgCl p} (ι : ℂ ≃+* PadicAlgCl ℓ)
    {ρ : Representation ℂ A'.Total V} (c : PlaceContinuous κ.toRingHom ρ)
    (ir : ρ.IsIrreducible) (det : determinantFinite ρ) :
    C.Lift ι.toRingHom ρ ∧ ∀ a ∈ C.points, PureAt ρ (C.map a) := by
  obtain ⟨t,u⟩ := F.absolute d surj ι c ir det
  exact ⟨t, fun a ha => (u a ha).pureAt⟩

/-- Join tests through a common auxiliary point on two curves.
Each curve maps surjectively on arithmetic fundamental groups, and
the choice is independent of the coefficient system. -/
structure EnoughCurves (D : Set A) (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] : Prop where
  nonempty : D.Nonempty
  through : CommonTests D fun x y => ∃ C : Curve D, Function.Surjective C.map ∧
    x ∈ C.map '' C.points ∧ y ∈ C.map '' C.points ∧ Nonempty (C.FunctionField p ℓ)

theorem EnoughCurves.dense (h : EnoughCurves D p ℓ) : Dense D := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨_,C,u,_⟩ := h.through.one x hx
  exact (u.denseRange.dense_image C.cont C.dense).mono (mapsTo_iff_image_subset.mp C.test)

variable [Group.FG G] {s : G →* B} {κ : ℂ ≃+* PadicAlgCl p}
  {ι : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ A'.Total V}

theorem EnoughCurves.data (h : EnoughCurves D' p ℓ) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ)
    (near : NearIdentity ι.toRingHom D' ρ) : CurveData ι.toRingHom D' ρ := by
  refine ⟨near,?_,?_⟩
  · obtain ⟨x,hx⟩ := h.nonempty
    obtain ⟨_,C,u,_,_,⟨F⟩⟩ := h.through.one x hx
    exact ⟨C,u,(F.lift d u ι c ir det).1⟩
  apply h.through.mono
  rintro x y ⟨C,u,a,b,⟨F⟩⟩
  exact ⟨C,a,b,(F.lift d u ι c ir det).1⟩

/-- A companion on each surjective test curve controls the sizes at the
target place before we glue the companions. -/
theorem EnoughCurves.unitsAt (h : EnoughCurves D' p ℓ) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) : ∀ x ∈ D', UnitsAt ι.toRingHom ρ x := by
  intro x hx
  obtain ⟨_,C,u,⟨a,ha,rfl⟩,_,⟨F⟩⟩ := h.through.one x hx
  obtain ⟨τ,t,l⟩ := (F.polynomials d u ι c ir det).1
  intro z hz
  rw [l a ha] at hz
  exact t.unitsAt a z hz

theorem EnoughCurves.absolute (h : EnoughCurves D' p ℓ) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) : ∀ x ∈ D', AbsolutelyPureAt ρ x := by
  intro x hx
  obtain ⟨_,C,u,⟨a,ha,rfl⟩,_,⟨F⟩⟩ := h.through.one x hx
  exact (F.absolute d u ι c ir det).2 a ha

theorem EnoughCurves.pure (h : EnoughCurves D' p ℓ) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) : ∀ x ∈ D', PureAt ρ x := by
  exact fun x hx => (h.absolute d c ir det ι x hx).pureAt

/-- Starting with Frobenius roots on curves and congruences near one,
obtain a semisimple companion on the ambient arithmetic group. -/
theorem EnoughCurves.companion [IsTopologicalGroup B] [T2Space B] (h : EnoughCurves D' p ℓ)
    (d : DenseRange s) (pow : ∀ a ∈ D', ∀ n : ℕ, 0 < n → a^n ∈ D')
    (c : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ)
    (near : NearIdentity ι.toRingHom D' ρ) :
    ∃ τ : Representation ℂ A'.Total V, PlaceContinuous ι.toRingHom τ ∧
      τ.IsSemisimpleRepresentation ∧ determinantFinite τ ∧
      ∀ x ∈ D', (ρ x).charpoly = (τ x).charpoly := by
  obtain ⟨σ,t,e⟩ := (h.data d c ir det near).glue
  obtain ⟨τ,ss,u,f⟩ := semisimple_character t
  have agree : ∀ x ∈ D', (ρ x).charpoly = (τ x).charpoly := by
    intro x hx
    rw [charpoly_of_character f]
    apply charpoly_of_powers
    intro n
    cases n with
    | zero => rw [pow_zero,pow_zero]
    | succ k =>
      rw [← map_pow,← map_pow]
      exact (e _ (pow x hx _ (Nat.succ_pos k))).symm
  exact ⟨τ,u,ss,finite_det_of_charpoly h.dense u det agree,agree⟩

end CatLib.Frobenius.External.Companion
