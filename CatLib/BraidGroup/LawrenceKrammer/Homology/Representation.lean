/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Homological/Representation.
-/
module

public import CatLib.AlgebraicTopology.SingularHomology.Representation
public import CatLib.BraidGroup.LawrenceKrammer.Homology.Cover
public import CatLib.BraidGroup.LawrenceKrammer.Homology.Lift
public import CatLib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

/-!
# The homological Lawrence–Krammer representation

Let `P` be a finite set of marked interior points of the closed unit disc, `C` the configuration
space of unordered pairs of distinct unmarked points of the disc and `LKCover P` its covering
space with covering group `ℤ × ℤ`.  A homeomorphism of the disc that fixes the boundary and
preserves `P` acts on `C`, and this action lifts to the covering space.  The lifts act on the
homology of the covering space by automorphisms that are linear over the group ring
`ℤ[ℤ × ℤ] = ℤ[q, q⁻¹, t, t⁻¹]` of the covering group, and isotopic homeomorphisms act in the same
way.  The resulting representation of the braid group on the homology of degree two is the
Lawrence–Krammer representation in its topological form.

## Main definitions

* `CatLib.DiscBraid.LKCover.lift P`: the lift to the covering space of the action of the homeomorphisms.
* `CatLib.DiscBraid.coverHomology P k`: the homology of degree `k` of the covering space, a module over the
  group ring of the covering group.
* `CatLib.DiscBraid.coverHomologyRep P k`: the representation of the braid group on it.
-/

open CategoryTheory

namespace CatLib.DiscBraid

variable (P : Finset (Metric.ball (0 : ℂ) 1))

namespace LKCover

/-- A self-map `F` of the cover is a lift of the member `h` of `discHomeoGroup P` when it is
continuous, lies above the action of `h` on the configuration space, commutes with the covering
transformations and fixes the base point. -/
def IsLift (h : discHomeoGroup P) (F : LKCover P → LKCover P) : Prop :=
  Continuous F ∧ (∀ x, proj P (F x) = PairConfig.map P h (proj P x)) ∧
    (∀ a x, F (deck P a x) = deck P a (F x)) ∧ F (base P) = base P

/-- Every member of `discHomeoGroup P` has a lift. -/
theorem exists_isLift (h : discHomeoGroup P) : ∃ F, IsLift P h F :=
  exists_lift P h

variable {P}

/-- A member of `discHomeoGroup P` has only one lift. -/
theorem IsLift.unique {h : discHomeoGroup P} {F F' : LKCover P → LKCover P}
    (hF : IsLift P h F) (hF' : IsLift P h F') : F = F' :=
  eq_of_proj_eq P hF.1 hF'.1 (fun x => (hF.2.1 x).trans (hF'.2.1 x).symm) hF.2.2.1 hF'.2.2.1
    (hF.2.2.2.trans hF'.2.2.2.symm)

/-- Lifts compose. -/
theorem IsLift.comp {h g : discHomeoGroup P} {F G : LKCover P → LKCover P}
    (hF : IsLift P h F) (hG : IsLift P g G) : IsLift P (h * g) (F ∘ G) := by
  refine ⟨hF.1.comp hG.1, fun x => ?_, fun a x => ?_, ?_⟩
  · show proj P (F (G x)) = PairConfig.map P (h * g) (proj P x)
    rw [hF.2.1, hG.2.1]
    exact (PairConfig.mapFun_mul P h g _).symm
  · show F (G (deck P a x)) = deck P a (F (G x))
    rw [hG.2.2.1, hF.2.2.1]
  · show F (G (base P)) = base P
    rw [hG.2.2.2, hF.2.2.2]

variable (P)

/-- The identity map of the cover is the lift of the identity. -/
theorem isLift_one : IsLift P 1 id :=
  ⟨continuous_id, fun _ => (PairConfig.mapFun_one P _).symm, fun _ _ => rfl, rfl⟩

/-- The lift to the cover of the action of a member `h` of `discHomeoGroup P`, as a map. -/
noncomputable def liftFun (h : discHomeoGroup P) : LKCover P → LKCover P :=
  Classical.choose (exists_isLift P h)

/-- The map `liftFun P h` is the lift of `h`. -/
theorem isLift_liftFun (h : discHomeoGroup P) : IsLift P h (liftFun P h) :=
  Classical.choose_spec (exists_isLift P h)

/-- The lift of a composite is the composite of the lifts. -/
theorem liftFun_mul (h g : discHomeoGroup P) (x : LKCover P) :
    liftFun P (h * g) x = liftFun P h (liftFun P g x) :=
  congrFun ((isLift_liftFun P (h * g)).unique ((isLift_liftFun P h).comp (isLift_liftFun P g))) x

/-- The lift of the identity is the identity. -/
theorem liftFun_one (x : LKCover P) : liftFun P 1 x = x :=
  congrFun ((isLift_liftFun P 1).unique (isLift_one P)) x

/-- The lift to the covering space `LKCover P` of the action on the configuration space of the
homeomorphisms of the disc that fix the boundary and preserve the marked points.  The lift of
`h` is the homeomorphism `F` of the covering space such that `F` lies above the action of `h`,
that is `proj (F x) = {h y, h z}` when `proj x = {y, z}`, such that `F` fixes the base point of
the covering space, and such that `F` commutes with the covering transformations; there is
exactly one continuous map with these properties.  Lifting is a homomorphism of groups.

See more: bigelow-braid-groups-linear p.2
Convention: besides fixing the base point, the lift is required to commute with the covering transformations; this pins it down also when the covering space is not connected, which happens when there are no marked points. -/
noncomputable def lift : discHomeoGroup P →* (LKCover P ≃ₜ LKCover P) where
  toFun h :=
    { toFun := liftFun P h
      invFun := liftFun P h⁻¹
      left_inv := fun x => by rw [← liftFun_mul, inv_mul_cancel, liftFun_one]
      right_inv := fun x => by rw [← liftFun_mul, mul_inv_cancel, liftFun_one]
      continuous_toFun := (isLift_liftFun P h).1
      continuous_invFun := (isLift_liftFun P h⁻¹).1 }
  map_one' := by
    ext x
    exact liftFun_one P x
  map_mul' h g := by
    ext x
    exact liftFun_mul P h g x

/-- The lifts of the members of `discHomeoGroup P` commute with the covering transformations. -/
theorem lift_deck (h : discHomeoGroup P) (a : Multiplicative (ℤ × ℤ)) (x : LKCover P) :
    lift P h (deck P a x) = deck P a (lift P h x) :=
  (isLift_liftFun P h).2.2.1 a x

end LKCover

open AlgebraicTopology

/-- The deck group acts through its homeomorphisms of the logarithmic cover. -/
noncomputable abbrev deckRep (R : Type) [CommRing R] (k : ℕ) :=
  singularHomologyRepresentation R k (LKCover.deck P)

/-- The lifted homeomorphisms commute with the deck group, hence act linearly
over the Laurent group ring in every homological degree. -/
noncomputable def liftHomologyEnd (R : Type) [CommRing R] (k : ℕ) :
    discHomeoGroup P →*
      Module.End (MonoidAlgebra R (Multiplicative (ℤ × ℤ))) (deckRep P R k).asModule :=
  singularHomologyCommutingAction R k (LKCover.deck P) (LKCover.lift P) (LKCover.lift_deck P)

/-- A member of `discHomeoGroup P` that is isotopic to the identity through the group acts
trivially on the homology of the cover: the isotopy lifts to a homotopy from the identity of the
cover to the lift of the homeomorphism. -/
theorem liftHomologyEnd_eq_one (R : Type) [CommRing R] (k : ℕ) {h : discHomeoGroup P}
    (hh : h ∈ Homeomorph.isotopicToOne (discHomeoGroup P)) : liftHomologyEnd P R k h = 1 := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦdeck, hΦbase⟩ :=
    LKCover.exists_homotopy_of_isotopicThrough P h (Homeomorph.mem_isotopicToOne.1 hh).symm
  have hlift : LKCover.IsLift P h fun x => Φ (1, x) :=
    ⟨hΦ.comp (continuous_const.prodMk continuous_id), hΦ1, hΦdeck, hΦbase⟩
  have heq : ∀ x, Φ (1, x) = LKCover.lift P h x := fun x =>
    congrFun (hlift.unique (LKCover.isLift_liftFun P h)) x
  have hhom : (ContinuousMap.id (LKCover P)).Homotopic
      ((LKCover.lift P h : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) :=
    ⟨{ toFun := Φ
       continuous_toFun := hΦ
       map_zero_left := hΦ0
       map_one_left := heq }⟩
  ext v
  show AlgebraicTopology.singularHomologyEnd (LKCover P) R k _ v = v
  rw [← AlgebraicTopology.singularHomologyEnd_eq_of_homotopic (LKCover P) R k hhom, AlgebraicTopology.singularHomologyEnd_id]
  rfl

noncomputable section

/-- The homology `H_k` of the covering space `LKCover P`, as a module over the ring
`Λ = ℤ[q, q⁻¹, t, t⁻¹]` of Laurent polynomials in two variables.  The underlying group is the
singular homology of degree `k` with integer coefficients; `Λ` is the group ring over `ℤ` of the
covering group `ℤ × ℤ`, and the element of `Λ` given by a covering transformation acts by the map
that the covering transformation induces on homology.

See more: bigelow-braid-groups-linear p.2
Convention: `Λ` is `MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))`, with `q` the group element `(1, 0)` and `t` the group element `(0, 1)`; the degree `k` is a parameter, the source's module being the case `k = 2`. -/
def coverHomology (k : ℕ) : Type :=
  (deckRep P ℤ k).asModule
deriving AddCommGroup, Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

end

/-- The Lawrence–Krammer representation in its topological form: the homomorphism from the
braid group of the disc with marked points `P`, the group of isotopy classes of the
homeomorphisms of the disc that fix the boundary and preserve `P`, to the group of automorphisms
of the module `coverHomology P k` over `Λ = ℤ[q, q⁻¹, t, t⁻¹]`.  The class of a homeomorphism `h`
goes to the automorphism induced on the homology of the covering space by the lift of the action
of `h` that fixes the base point.

See more: bigelow-braid-groups-linear p.2
Convention: the general linear group of a module is the group of units of its ring of linear endomorphisms; the degree `k` is a parameter, the source's representation being the case `k = 2`. -/
noncomputable def coverHomologyRep (k : ℕ) : DiscBraidGroup P →*
    LinearMap.GeneralLinearGroup (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P k) :=
  QuotientGroup.lift (Homeomorph.isotopicToOne (discHomeoGroup P))
    (liftHomologyEnd P ℤ k).toHomUnits fun _ hh =>
      Units.ext (liftHomologyEnd_eq_one P ℤ k hh)

end CatLib.DiscBraid
