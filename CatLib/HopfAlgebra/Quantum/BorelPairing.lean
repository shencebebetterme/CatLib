/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:02:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.BorelLayer
public import CatLib.HopfAlgebra.BalancedProjections

/-! # Recovering dual generators from paired quantum Borels -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel
open Coalgebra WithConv CoradicalGenerators TriangularDecomposition
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section
variable {k B H : Type*} [Field k] [AddCommGroup B] [Module k B] [Coalgebra k B]
    [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "D" => WithConv (B →ₗ[k] k)

theorem radical_of_retract (a : B →ₗc[k] H) (p : H →ₗc[k] B) (hp : ∀ x, p (a x) = x)
    (pt : IsPointedCoalgebra k H) (f : D) (hf : ∀ g : GroupLike k B, f.ofConv g.val = 0) :
    f ∈ Ring.jacobson (D) := by
  let r := (a.convPrecomp (A := k)).toRingHom
  have e (t : D) : r (p.convPrecomp t) = t := by
    apply WithConv.ext
    refine LinearMap.ext fun x => ?_
    change t.ofConv (p (a x)) = t.ofConv x
    rw [hp]
  have : RingHomSurjective r := ⟨fun t => ⟨_,e t⟩⟩
  have h : p.convPrecomp f ∈ Ring.jacobson (WithConv (H →ₗ[k] k)) :=
    pt.mem_jacobson_of_vanishes_on_groupLike fun g => hf ⟨_,g.isGroupLikeElem_val.map p⟩
  exact (e f) ▸ (show r (p.convPrecomp f) ∈ Ring.jacobson (D) from Ring.le_comap_jacobson r h)

theorem eval_mul (f g : D) (a : GroupLike k B) :
    (f*g).ofConv a.val = f.ofConv a.val * g.ofConv a.val := by
  rw [LinearMap.convMul_apply,a.isGroupLikeElem_val.comul_eq_tmul_self,
    TensorProduct.map_tmul,LinearMap.mul'_apply]

theorem vanish_of_weight (f t : D) (ht : IsUnit t) {c : k} (hc : c ≠ 1)
    (e : t * f = c • (f * t)) (a : GroupLike k B) : f.ofConv a.val = 0 := by
  have ne : t.ofConv a.val ≠ 0 := by
    obtain ⟨u,rfl⟩ := ht
    intro hz
    have h := eval_mul u.val u.inv a
    rw [u.val_inv,hz,zero_mul,LinearMap.convOne_apply,a.isGroupLikeElem_val.counit_eq_one,map_one] at h
    exact one_ne_zero h
  have h := congrArg (fun g : D => g.ofConv a.val) e
  rw [eval_mul,ofConv_smul,LinearMap.smul_apply,eval_mul,smul_eq_mul,mul_comm (t.ofConv _),
    ← mul_assoc,mul_left_inj' ne] at h
  by_contra nz
  exact hc (mul_right_cancel₀ nz (h.symm.trans (one_mul _).symm))

end

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}
    {D : Datum k ι} {π : U D →ₐc[k] H}
    {B : Type*} [Ring B] [HopfAlgebra k B] {sign : Bool}

local notation "Γ" => GroupLike k H

/-- One Borel in the double presentation, split over the common torus. -/
structure Side (π : U D →ₐc[k] H) (sign : Bool) (B : Type*) [Ring B] [HopfAlgebra k B] where
  incl : B →ₐc[k] H
  inj : Function.Injective incl
  split : SplitTorus k (MonoidAlgebra k (GroupLike k H)) B
  toral : ∀ t, incl (split.s t) = MonoidAlgebra.liftGroupLikeBialgHom t
  root : ι → B
  simple : ∀ i, incl (root i) = π (direction D (some (i,sign)))
  generate : Algebra.adjoin k (Set.range (split.s ∘ MonoidAlgebra.of k (GroupLike k H)) ∪
    Set.range root) = ⊤

namespace Side
variable (s : Side π sign B)

def torus : (Γ) →* B := s.split.s.toAlgHom.toMonoidHom.comp (MonoidAlgebra.of k (Γ))

theorem torus_val (g : Γ) : s.incl (s.torus g) = g.val :=
  (s.toral _).trans (liftGroupLikeBialgHom_basis k H g)

theorem normalize_toral (i j : ι) :
    s.torus (QuantumGroup.toral π i) * s.root j =
      (if sign then D.w i j else (D.w i j)⁻¹) • (s.root j * s.torus (QuantumGroup.toral π i)) := by
  apply s.inj
  rw [map_mul,map_smul,map_mul,torus_val,s.simple]
  change π (K D i) * _ = _ • (_ * π (K D i))
  cases sign
  · simpa only [direction, map_mul,map_smul,Bool.false_eq_true,ite_false] using
      congrArg π (K_mul_F D i j)
  · simpa only [direction,map_mul,map_smul,ite_true] using congrArg π (K_mul_E D i j)

variable [FiniteDimensional k H]

theorem normalize (surj : Function.Surjective π) (i : ι) (g : Γ) :
    ∃ c : k, s.root i * s.torus g = c • (s.torus g * s.root i) := by
  induction toral_generators π surj g using Submonoid.closure_induction with
  | one => exact ⟨1,by simp⟩
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    let w := if sign then D.w j i else (D.w j i)⁻¹
    have ne : w ≠ 0 := by unfold w; split <;> simp [D.w_ne_zero]
    exact ⟨w⁻¹,by rw [s.normalize_toral]; exact (inv_smul_smul₀ ne _).symm⟩
  | mul x y _ _ a b =>
    obtain ⟨r,hr⟩ := a
    obtain ⟨t,ht⟩ := b
    exact ⟨r*t,by rw [map_mul,← mul_assoc,hr,smul_mul_assoc,mul_assoc,ht,
      mul_smul_comm,smul_smul,← mul_assoc]⟩

variable {C : Type*} [Ring C] [HopfAlgebra k C] {other : Bool}
    (t : Side π other C)

def presentation (surj : Function.Surjective π) (hw : ∀ i, D.w i i ≠ 1)
    (rad : ∀ f : WithConv (B →ₗ[k] k), (∀ g : GroupLike k B, f.ofConv g.val = 0) →
      f ∈ Ring.jacobson (WithConv (B →ₗ[k] k)))
    (e : C ≃ₐ[k] WithConv (B →ₗ[k] k)) : Presentation k B (Γ) ι where
  torus := e.toAlgHom.toMonoidHom.comp t.torus
  root i := e (t.root i)
  normal i g := by
    obtain ⟨c,hc⟩ := t.normalize surj i g
    have eq := congrArg e hc
    rw [map_mul,map_smul,map_mul] at eq
    exact ⟨c,eq⟩
  radical i := by
    apply rad
    have r := congrArg e (t.normalize_toral i i)
    rw [map_mul,map_smul,map_mul] at r
    apply vanish_of_weight _ _ (IsUnit.map e (IsUnit.map t.torus (Group.isUnit (QuantumGroup.toral π i)))) _ r
    split
    · exact hw _
    · exact inv_ne_one.mpr (hw _)
  generate := by
    have h := Algebra.adjoin_image k e.toAlgHom
      (Set.range (t.split.s ∘ MonoidAlgebra.of k (Γ)) ∪ Set.range t.root)
    rw [t.generate,Algebra.map_top,(AlgHom.range_eq_top _).mpr e.surjective,
      Set.image_union,← Set.range_comp,← Set.range_comp] at h
    exact h

def dualPresentation (surj : Function.Surjective π) (pt : IsPointedCoalgebra k H)
    (hw : ∀ i, D.w i i ≠ 1) (p : H →ₗc[k] B) (hp : ∀ x, p (s.incl x) = x)
    (e : C ≃ₐ[k] WithConv (B →ₗ[k] k)) : Presentation k B (Γ) ι :=
  presentation t surj hw (radical_of_retract s.incl.toCoalgHom p hp pt) e

omit [FiniteDimensional k H] in
theorem contains (v : GroupLike k H × Option ι) : ∃ x,
    s.incl x = layerVector π (halfIndex sign v) := by
  rcases v with ⟨g,_|i⟩
  · exact ⟨s.torus g,by simp [torus_val,halfIndex,layerVector,direction]⟩
  · exact ⟨s.torus g * s.root i,by rw [map_mul,torus_val,s.simple]; rfl⟩

def half (surj : Function.Surjective π) (pt : IsPointedCoalgebra k H)
    (hw : ∀ i, D.w i i ≠ 1) (p : H →ₗc[k] B) (hp : ∀ x, p (s.incl x) = x)
    (e : C ≃ₐ[k] WithConv (B →ₗ[k] k)) : Half π sign B where
  incl := s.incl.toCoalgHom
  proj := p
  fixes v := by
    obtain ⟨x,hx⟩ := s.contains v
    rw [← hx,hp]; rfl
  dual := s.dualPresentation t surj pt hw p hp e

end Side
variable [IsAlgClosed k] [FiniteDimensional k H]
    [Fintype ι] [DecidableEq ι]
    {P N : Type*} [Ring P] [HopfAlgebra k P] [Ring N] [HopfAlgebra k N]
    [FiniteDimensional k P] [FiniteDimensional k N]

open scoped TensorProduct

omit [Fintype ι] [DecidableEq ι] [IsAlgClosed k] [FiniteDimensional k P]
    [FiniteDimensional k N] in
/-- Straightening only needs the mixed relations. -/
theorem product_surjective (pos : Side π true P) (neg : Side π false N)
    (surj : Function.Surjective π) :
    Function.Surjective (product pos.incl.toCoalgHom neg.incl.toCoalgHom) := by
  let M := (product pos.incl.toCoalgHom neg.incl.toCoalgHom).toLinearMap.range
  have pair (x : P) (y : N) : pos.incl x * neg.incl y ∈ M := ⟨x ⊗ₜ[k] y,rfl⟩
  have right (z : H) (hz : z ∈ M) (y : N) : z * neg.incl y ∈ M := by
    obtain ⟨w,rfl⟩ := hz
    induction w using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,add_mul]; exact M.add_mem a b
    | tmul x w =>
      change pos.incl x * neg.incl w * neg.incl y ∈ M
      rw [mul_assoc,← map_mul]
      exact pair _ _
  have tor (z : H) (hz : z ∈ M) (g : Γ) : z * g.val ∈ M := by
    rw [← neg.torus_val]; exact right _ hz _
  have lower (z : H) (hz : z ∈ M) (j : ι) : z * π (F D j) ∈ M := by
    have h : neg.incl (neg.root j) = π (F D j) := neg.simple j
    rw [← h]; exact right _ hz _
  have raise (x : P) (y : N) (i : ι) : pos.incl x * neg.incl y * π (E D i) ∈ M := by
    have hy : y ∈ (Algebra.adjoin k (Set.range neg.torus ∪ Set.range neg.root)).toSubmodule := by
      rw [show Algebra.adjoin k (Set.range neg.torus ∪ Set.range neg.root) = ⊤ from neg.generate]
      trivial
    rw [Algebra.adjoin_eq_span] at hy
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero,mul_zero,zero_mul]; exact M.zero_mem
    | add _ _ _ _ a b => rw [map_add,mul_add,add_mul]; exact M.add_mem a b
    | smul _ _ _ a => rw [map_smul,mul_smul_comm,smul_mul_assoc]; exact M.smul_mem _ a
    | mem y hy =>
      induction hy using Submonoid.closure_induction_right with
      | one =>
        have h : pos.incl (pos.root i) = π (E D i) := pos.simple i
        simpa only [map_mul,map_one,mul_one,h] using pair (x * pos.root i) 1
      | mul_right y _ w hw ih =>
        rw [map_mul,← mul_assoc,mul_assoc _ (neg.incl w)]
        rcases hw with ⟨g,rfl⟩|⟨j,rfl⟩
        · rw [neg.torus_val]
          have he : ∃ c : k, g.val * π (E D i) = c • (π (E D i) * g.val) := by
            induction toral_generators π surj g using Submonoid.closure_induction with
            | one => exact ⟨1,by simp⟩
            | mem _ h =>
              obtain ⟨j,rfl⟩ := h
              exact ⟨D.w j i,by simpa only [map_mul,map_smul,toral] using congrArg π (K_mul_E D j i)⟩
            | mul a b _ _ ha hb =>
              obtain ⟨c,hc⟩ := ha
              obtain ⟨d,hd⟩ := hb
              change ∃ t : k, a.val * b.val * _ = t • (_ * (a.val * b.val))
              exact ⟨d*c,by rw [mul_assoc,hd,mul_smul_comm,← mul_assoc,hc,
                smul_mul_assoc,smul_smul,mul_assoc]⟩
          obtain ⟨c,hc⟩ := he
          rw [hc,mul_smul_comm,← mul_assoc]
          exact M.smul_mem _ (tor _ ih _)
        · rw [neg.simple]
          change _ * (π (F D j) * π (E D i)) ∈ M
          by_cases hij : i = j
          · subst j
            have e := congrArg π (commutator D i)
            rw [map_sub,map_mul,map_mul,map_smul,map_sub] at e
            obtain ⟨g,_,eg⟩ := toral_inverse π i
            have eq : π (F D i) * π (E D i) = π (E D i) * π (F D i) -
                D.coeff i • (π (K D i) - π (Kinv D i)) := by rw [← e,sub_sub_cancel]
            rw [eq,mul_sub,← mul_assoc,mul_smul_comm,mul_sub,← eg]
            exact M.sub_mem (lower _ ih _) (M.smul_mem _
              (M.sub_mem (tor _ (pair x y) (QuantumGroup.toral π i)) (tor _ (pair x y) g)))
          · rw [← map_mul,← E_mul_F D hij,map_mul,← mul_assoc]
            exact lower _ ih _
  have stable (z : H) (hz : z ∈ M) (a : Generator ι) : z * π (gen D a) ∈ M := by
    cases a with
    | K i => exact tor _ hz (QuantumGroup.toral π i)
    | Kinv i =>
      obtain ⟨g,_,eg⟩ := toral_inverse π i
      change z * π (Kinv D i) ∈ M
      rw [← eg]; exact tor _ hz _
    | F i => exact lower _ hz _
    | E i =>
      obtain ⟨w,rfl⟩ := hz
      induction w using TensorProduct.inductionOn with
      | add _ _ a b => rw [map_add,add_mul]; exact M.add_mem a b
      | tmul x y => exact raise x y i
  intro z
  obtain ⟨x,rfl⟩ := surj z
  change π x ∈ M
  have hx : x ∈ (Algebra.adjoin k (Set.range (gen D))).toSubmodule := by
    rw [adjoin_range_gen]; trivial
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact M.zero_mem
  | add _ _ _ _ a b => rw [map_add]; exact M.add_mem a b
  | smul _ _ _ a => rw [map_smul]; exact M.smul_mem _ a
  | mem x hx =>
    induction hx using Submonoid.closure_induction_right with
    | one => simpa using pair 1 1
    | mul_right y _ w hw ih =>
      obtain ⟨i,rfl⟩ := hw
      rw [map_mul]; exact stable _ ih _

/-- Theorem 5.1 for the balanced double presentation. The two Borel algebras
are dual to the coalgebras of the opposite halves. -/
theorem simple_of_pairing (pos : Side π true P) (neg : Side π false N)
    (ep : N ≃ₐ[k] WithConv (P →ₗ[k] k)) (en : P ≃ₐ[k] WithConv (N →ₗ[k] k))
    (ker : (product pos.incl.toCoalgHom neg.incl.toCoalgHom).toLinearMap.ker ≤
      TriangularDecomposition.relations pos.split neg.split)
    {l : ℕ} (hq : IsPrimitiveRoot D.q l) (hd : ∀ i, (D.d i).Coprime l)
    (det : l.Coprime D.A.det.natAbs) (odd : Odd l) (hl : 1 < l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    {L : Type u} [Ring L] [HopfAlgebra k L] (f : H →ₐc[k] L)
    (nontriv : f.toAlgHom ≠ (Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H)) :
    Function.Injective f := by
  have onto := product_surjective pos neg surj
  have d : Balanced pos.split neg.split pos.incl neg.incl :=
    ⟨fun t => (pos.toral t).trans (neg.toral t).symm,onto,ker⟩
  obtain ⟨p,n,hp,hn⟩ := d.projections
  have pp (x : P) : p (pos.incl x) = x := by simpa using hp x 1
  have nn (y : N) : n (neg.incl y) = y := by simpa using hn 1 y
  have np (x : P) : n (pos.incl x) = neg.split.s (pos.split.r x) := by simpa using hn x 1
  have pn (y : N) : p (neg.incl y) = pos.split.s (neg.split.r y) := by simpa using hp 1 y
  have pt := SkewGeneration.pointed (skew_generated π surj)
  have hw (i : ι) := (diagonal_primitive D hq odd i (hd i)).ne_one hl
  let a := pos.half neg surj pt hw p pp ep
  let b := neg.half pos surj pt hw n nn en
  refine simple a b ⟨onto,?_,?_,?_⟩ hq hd det odd hl surj fin conn powK f nontriv
  · intro x y
    change pos.incl (p (pos.incl x * neg.incl y)) =
      pos.incl x * pos.incl (p (neg.incl (n (neg.incl y))))
    rw [hp,map_mul,nn,pn]
  · intro x y
    change pos.incl (p (neg.incl (n (pos.incl x * neg.incl y)))) =
      pos.incl (p (neg.incl (n (pos.incl x)))) * pos.incl (p (neg.incl (n (neg.incl y))))
    rw [hn,nn,np,pn,pn,pn,map_mul,map_mul,map_mul]
  · intro x y
    change neg.incl (n (pos.incl x * neg.incl y)) =
      pos.incl (p (neg.incl (n (pos.incl x)))) * neg.incl y
    rw [hn,map_mul,np,pn,neg.split.retract,d.same]

end CatLib.QuantumGroup.Borel
