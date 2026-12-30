/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:17:22 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.MonomialCenter
public import CatLib.FusionCategory.FusionMultiplicity.PathCoordinates
public import CatLib.FusionCategory.Center.Fusion

/-! # Simplicity and isomorphism tests for monomial half-braidings -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.MonomialCrossing
open CategoryTheory MonoidalCategory FusionChannels FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {M : Type} [Fintype M] [DecidableEq M] {N : Rules I M}
    {P Q : MonomialCrossing N k} {D : N.Recoupling k} {p : P.Hexagon D} {q : Q.Hexagon D}

def underlying (f : P.central D p ⟶ Q.central D q) : P.carrier ⟶ Q.carrier := f.f

def entry (f : P.central D p ⟶ Q.central D q) (a : I) : k :=
  Q.coeff a (component (underlying f) a (P.v a))

theorem entry_apply (f : P.central D p ⟶ Q.central D q) (a : I) :
    component (underlying f) a (P.v a) = entry f a • Q.v a :=
  (Q.span a _).symm

theorem entry_ne (e : P.central D p ≅ Q.central D q) {a : I} (ha : a ∈ P.support) :
    entry e.hom a ≠ 0 := by
  intro z
  have eq : underlying e.hom ≫ underlying e.inv = 𝟙 P.carrier := congrArg Center.Hom.f e.hom_inv_id
  have t := congrArg (fun f => P.coeff a (component f a (P.v a))) eq
  simp only [component_comp,component_id,entry_apply e.hom,z,zero_smul,map_zero,P.coeff_v ha] at t
  exact zero_ne_one t

theorem support_eq (e : P.central D p ≅ Q.central D q) : P.support = Q.support := by
  have forward {R S : MonomialCrossing N k} {r : R.Hexagon D} {s : S.Hexagon D}
      (u : R.central D r ≅ S.central D s) : R.support ⊆ S.support := by
    intro a ha
    by_contra hn
    apply entry_ne u ha
    rw [entry,S.off hn (component (underlying u.hom) a (R.v a)),map_zero]
  exact Set.Subset.antisymm (forward e) (forward e.symm)

theorem intertwine (f : P.central D p ⟶ Q.central D q)
    {a b c : I} (ha : a ∈ P.support) (ha' : a ∈ Q.support)
    {u : M} (ad : N.allows a b c u) (same : Q.σ b a = P.σ b a) :
    entry f a * Q.R a b c = P.R a b c * entry f (P.σ b a) := by
  let Y := GradedVec.line k b
  have eq : N.tensorHom (underlying f) (𝟙 Y) ≫ Q.cross Y = P.cross Y ≫ N.tensorHom (𝟙 Y) (underlying f) := f.comm Y
  let t := N.pure P.carrier Y a b c u (P.v a) (lineOne b)
  have w := congrArg (fun g => component g c t) eq
  dsimp only [t] at w
  simp only [component_comp,tensorHom_pure,component_id,entry_apply f a,map_smul,
    LinearMap.smul_apply,Q.cross_v Y a b c ha',P.cross_v Y a b c ha,entry_apply f (P.σ b a)] at w
  have r := congrArg (fun x => N.contract b (P.σ b a) c (lineCoord b) (Q.coeff _) x) w
  have h1 := Q.mem b a ha'
  rw [same] at h1
  have h2 := ad
  rw [P.channel _ ha] at h2
  have swap : N.pure Y Q.carrier b (Q.σ b a) c u (lineOne b) (Q.v _) =
      N.pure Y Q.carrier b (P.σ b a) c u (lineOne b) (Q.v _) :=
    congrArg (fun i => N.pure Y Q.carrier b i c u (lineOne b) (Q.v i)) same
  have norm : N.contract b (P.σ b a) c (lineCoord b) (Q.coeff _) (N.pure Y Q.carrier b
      (P.σ b a) c u (lineOne b) (Q.v _)) = 1 := by
    unfold Y
    rw [contract_pure _ h2,Q.coeff_v h1,lineCoord_one,one_mul]
  simpa only [swap,map_smul,norm,smul_eq_mul,mul_one] using r

theorem fixed_scalar (e : P.central D p ≅ Q.central D q) {a b c : I} (ha : a ∈ P.support)
    {u : M} (ad : N.allows a b c u) (l : P.σ b a = a) (r : Q.σ b a = a) :
    P.R a b c = Q.R a b c := by
  have t := intertwine e.hom ha ((support_eq e) ▸ ha) ad (r.trans l.symm)
  rw [l,mul_comm (P.R a b c)] at t
  exact (mul_left_cancel₀ (entry_ne e ha) t).symm

attribute [local instance] centerRigid FusionCategory.center

theorem simple [IsAlgClosed k] [CharZero k] [RigidCategory D.Space] (p : P.Hexagon D)
    {a : I} (ha : a ∈ P.support)
    (trans : ∀ i ∈ P.support, ∃ b c u, N.allows a b c u ∧ P.σ b a = i) :
    Simple (P.central D p) := by
  let := FusionCategory.ofExisting k D.Space
  let Z := P.central D p
  apply (IsMultifusionCategory.semisimple (k := k) Z).simple_of_scalar_end k
  have idz : 𝟙 Z ≠ 0 := by
    intro h
    have nz := entry_ne (Iso.refl Z) ha
    apply nz
    change entry (𝟙 Z) a = 0
    rw [h]
    change P.coeff a (component (0 : P.carrier ⟶ P.carrier) a (P.v a)) = 0
    simp
  let : Nontrivial (End Z) := ⟨1,0,fun h => idz (congrArg End.asHom h)⟩
  refine ⟨(algebraMap k (End Z)).injective,fun f => ⟨entry f.asHom a, End.ext ?_⟩⟩
  rw [Algebra.algebraMap_eq_smul_one]
  change entry f.asHom a • 𝟙 Z = f.asHom
  apply Center.ext
  change entry f.asHom a • 𝟙 P.carrier = underlying f.asHom
  apply hom_ext
  intro i
  apply LinearMap.ext
  intro x
  by_cases hi : i ∈ P.support
  · obtain ⟨b,c,u,ad,rfl⟩ := trans i hi
    have eq := intertwine f.asHom ha ha ad rfl
    rw [mul_comm (entry f.asHom a)] at eq
    have t := mul_left_cancel₀ (P.nz a ha b c ad) eq
    rw [← P.span _ x,component_smul_apply,component_id,map_smul,entry_apply,t,smul_comm]
  · simp [P.off hi x]

end CatLib.FusionMultiplicity.Rules.MonomialCrossing
