/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:30:44 +08:00
-/
import integrations.gln.PointNeighborhood

/-! # From divisorial inertia to point inertia

Work with finite quotients of the entire geometric group. If the
image of a point stabilizer is an ℓ-group, an étale neighborhood
retains exactly this image. Kummer theory would then supply a
ramified divisor for every nontrivial such image.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Geometric
open Valuations PurityLocalization
variable {R L Q : Type} [CommRing R] [IsDomain R] [Field L] [Group Q]
    {ℓ : ℕ} [Fact ℓ.Prime]
local notation "Ω" => FractionFieldClosure R
local notation "Ints" => LocalSystemEquidistribution.Ab R

private theorem finite_kernel {f : G0 R →* Q} (o : IsOpen (f.ker : Set (G0 R))) :
    ∃ T : Finset Ω, ∀ g : G0 R, (∀ t ∈ T, g.val t = t) → f g = 1 := by
  obtain ⟨U,op,e⟩ := isOpen_induced_iff.mp o
  have one : (1 : FractionFieldGaloisGroup R) ∈ U :=
    show (1 : G0 R) ∈ Subtype.val ⁻¹' U by rw [e]; exact f.ker.one_mem
  obtain ⟨T,h⟩ := PurityLocalization.fin (op.mem_nhds one)
  refine ⟨T.image Subtype.val,fun g hg => ?_⟩
  change g ∈ (f.ker : Set _)
  rw [← e]
  exact h g.val fun t ht => hg _ (Finset.mem_image_of_mem _ ht)

theorem Neighborhood.trivial [UniqueFactorizationMonoid R] [IsAlgClosed L]
    [Finite Q] {f : G0 R →* Q} (o : IsOpen (f.ker : Set (G0 R))) {y : Ints →+* L}
    (N : Neighborhood y f) (hq : IsPGroup ℓ ((inertia y).map f)) (hl : (ℓ : L) ≠ 0)
    (d : R) (yd : y (algebraMap R _ d) ≠ 0)
    (kills : ∀ g : G0 R, Divisor d g.val → f g = 1) :
    ∀ g ∈ inertia y, f g = 1 := by
  intro g hg
  by_contra ne
  obtain ⟨v,rfl⟩ := N.covers hg
  obtain ⟨T,fix⟩ := finite_kernel o
  let φ := (f.comp N.lift).codRestrict ((inertia y).map f) N.image
  have prop (w : Ω ≃ₐ[N.C] Ω) : φ w = 1 ↔ f (N.lift w) = 1 :=
    ⟨congrArg Subtype.val,fun e => Subtype.ext e⟩
  obtain ⟨a,b,σ,eq,move,ker⟩ := PurityKummerExtension.exists_kummer_generator₄ L hl hq φ T
    (fun w e => (prop w).mpr (fix _ fun x hx => (N.agreement w x).trans (e _ hx)))
    v (fun h => ne ((prop v).mp h))
  obtain ⟨u,hu,e⟩ := N.image σ
  obtain ⟨w,rfl⟩ := N.covers hu
  have move' : w a ≠ a := by
    intro ha
    have h := ker (σ⁻¹ * w) ((prop _).mpr (by
      rw [map_mul,map_inv,map_mul,map_inv,e,inv_mul_cancel]))
    rw [AlgEquiv.mul_apply,ha] at h
    exact move (σ.symm_apply_eq.mp h).symm
  obtain ⟨S,loc,roots,m,inv,unit⟩ := PurityLocalization.loc y hl (N.lift w).val (by
    intro x z h
    rw [← show act (N.lift w) x = z from Subtype.ext h]
    exact hu x)
  have d0 : d ≠ 0 := fun h => yd (by rw [h,map_zero,map_zero])
  obtain ⟨g,k,div,s,t⟩ := point_divisor L Fact.out d S roots (N.localize S m inv)
    (inv _ yd) d0 w (fun x hx hi h => by
      have q := unit x hx hi (by rw [N.agreement]; exact h)
      rwa [N.agreement] at q) a b eq move'
  have same : (N.lift k).val = g :=
    AlgEquiv.ext fun x => (N.agreement k x).trans (s x).symm
  exact t (ker k ((prop k).mpr (kills _ (by rw [same]; exact div))))

open adicCocycles

theorem vanishing [UniqueFactorizationMonoid R] [IsAlgClosed L] {y : Ints →+* L}
    (hl : (ℓ : L) ≠ 0) (d : R) (yd : y (algebraMap R _ d) ≠ 0)
    (localChart : ∀ {Q : Type} [Group Q] [Finite Q] (f : G0 R →* Q),
      IsOpen (f.ker : Set (G0 R)) → Nonempty (Neighborhood y f))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {α : Representation ℂ (G0 R) V} {κ : ℂ ≃+* PadicAlgCl ℓ}
    (c : PlaceContinuous κ.toRingHom α)
    (z : adicCocycles κ.toRingHom α) (trivial : ∀ g ∈ inertia y, α g = 1)
    (div : ∀ g : G0 R, Divisor d g.val → α g = 1 ∧ eval g z = 0) :
    ∀ g ∈ inertia y, eval g z = 0 := by
  intro g hg
  by_contra ne
  obtain ⟨Q,_,_,f,o,hq,k,n⟩ := finite_test c (inertia y) trivial z ne
  obtain ⟨N⟩ := localChart f o
  exact n (N.trivial o hq hl d yd (fun a h => k a (div a h).1 (div a h).2) g hg)

theorem at_zero {k : Type} [Field k] [Algebra k R] [Algebra.FiniteType k R] {d : R}
    {g : FractionFieldGaloisGroup R} (h : Divisor d g) : At k d 0 g := by
  obtain ⟨W,m,nz,-,-,v⟩ := h
  apply at_point W
  · refine ⟨m,(SpecializationValuationComparison.eq_iff _ _).mpr ⟨m d,?_⟩⟩
    exact mt (reduce_zero W m d).mpr nz
  intro x hx
  rw [pow_zero,pow_one]
  exact v x hx

theorem point_vanishing {J k : Type} [Field k] [Finite k] [Finite J] (hl : (ℓ : k) ≠ 0)
    {d : MvPolynomial J k} {V : Type} [AddCommGroup V] [Module ℂ V]
    {α : Representation ℂ (G0 (MvPolynomial J k)) V} {κ : ℂ ≃+* PadicAlgCl ℓ}
    (c : PlaceContinuous κ.toRingHom α) (z : adicCocycles κ.toRingHom α)
    (trivial : ∀ g : G0 (MvPolynomial J k), At k d 0 g.val → α g = 1)
    (div : ∀ g : G0 (MvPolynomial J k), Divisor d g.val → eval g z = 0)
    (g : G0 (MvPolynomial J k)) (pt : At k d 0 g.val) : eval g z = 0 := by
  obtain ⟨x,hx,y,e,h⟩ := pt
  have nz : (ℓ : AlgebraicClosure k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
    exact (map_ne_zero_iff _ (algebraMap k (AlgebraicClosure k)).injective).mpr hl
  refine vanishing nz d (y := y) (by rw [e]; exact hx) (fun f => neighborhood y x e f)
    c z (fun b hb => trivial b ⟨x,hx,point_of_inertia y x e hb⟩)
    (fun b hb => ⟨trivial b (at_zero hb),div b hb⟩) g ?_
  intro a
  simpa only [pow_zero,pow_one] using h a (act g a) rfl

end Geometric
end CatLib.Frobenius.Gln
