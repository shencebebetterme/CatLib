/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:42:55 +08:00
-/
import integrations.gln.CurveSpecialization

/-! # The inertia generators have puncture tests

The curve supplying an inertia element may have extra constants.
We count absolute degrees for the affine chart and relative degrees
for the individual function field.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension
open Set Filter PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Classical
namespace CurveMap
variable {J k F K A U : Type} [Field k] [Field F] [Field K] [Algebra F K]
  [Group A] [TopologicalSpace A] [Group U]
  {M : NormalExtension (MvPolynomial J k)} {D : MvPolynomial J k}
  {π : M.G →* A} {j : A →* U} {x : MvPolynomial J k →+* K}
  {t r p ℓ : ℕ} {v : P F K} {w : ValuationSubring (Cl K)}

variable [Finite k] [Finite J] [Finite F] [Fact t.Prime] [CharP k t]
    (global : B.IsFunField F K) {d : ℕ+} (size : Nat.card F = Nat.card k ^ d.val)
    (T : Specialization π x (Cl K)) (u : M.Unramified D π) (onto : Function.Surjective π)
    (b : ∃ n : ℕ+, Nonempty (Point D t n))

include global size onto in
theorem images (h : Good D x v) (g : GK K) (m : g ∈ (places F K).frobenius v) :
    T.map g ∈ ((u.classes t).tests b).forward := by
  obtain ⟨w,e,g,fr,rfl⟩ := m
  obtain ⟨n,a,h,q⟩ := occurs (t := t) T global size h e fr
  exact (u.forward_iff onto b _).mpr ⟨n,a,h,by rw [q,map_inv]⟩

variable [Fact p.Prime] [Fact ℓ.Prime]
    (hp : p ≠ t) (hl : ℓ ≠ t)
    (o : M.CurveOrders D (j.comp π) r) (hr : 0 < r)

include global size onto hp hl o hr in
theorem puncture [CharP F t] (nz : x D ≠ 0)
    (C : NormalExtension.Constants M k) (a : A →* ProInt) (deg : ∀ z, a (π z) = C.degree z)
    {g : GK K} (e : below w = v.val) (h : InertAt g w) :
    Puncture j ((u.classes t).tests b).forward a p ℓ t (Nat.card k) (T.map g) := by
  let bad := (eventually_cofinite.mp (good_cofinite global nz)).toFinset
  have ok (z : P F K) (hz : z ∉ bad) : Good D x z :=
    of_not_not (fun m => hz (Set.Finite.mem_toFinset _ |>.mpr m))
  let L : PuncturedTest j ((u.classes t).tests b).forward p ℓ :=
    ⟨F,K,global,Line.nonzero hp,Line.nonzero hl,T.map,T.cont,bad,
      fun z hz => unramified T u (ok z hz),
      fun z hz => images global size T u onto b (ok z hz),
      r,hr,fun z _ => orders T global nz o z⟩
  have pos := (FunctionFieldLFunctionRoots.base_holds _ _ global).2.2.2.2.2.2.1 v
  exact ⟨L,v,w,g,d.val*v.deg,inferInstanceAs (CharP F t),e,h,rfl,Nat.mul_pos d.pos pos.1,
    absolute_degree global size e,fun _ fr => degree T global size C a deg e fr⟩

include hp hl onto o hr in
theorem puncture_of_curve (c : Continuous π)
    (C : NormalExtension.Constants M k) (a : A →* ProInt) (deg : ∀ z, a (π z) = C.degree z)
    {z : M.G} (hz : z ∈ M.curveInertia D) :
    Puncture j ((u.classes t).tests b).forward a p ℓ t (Nat.card k) (π z) := by
  obtain ⟨K,_,⟨F,_,_,_,global⟩,x,y,w,g,nz,above,nt,i,l,act⟩ := hz
  have fg : B.IsFunField F K := global
  obtain ⟨ι,_⟩ := map_constants (x.comp MvPolynomial.C) fg.2.2
  have : CharP F t := charP_of_injective_ringHom ι.injective t
  obtain ⟨d,size⟩ := relative_degree ι
  let v : P F K := ⟨below w,valuation_mem _ _,nt⟩
  obtain ⟨T,ht⟩ := u.specialize_at c x nz y above
  obtain ⟨z',q,act'⟩ := T.lift g
  have ne : y (algebraMap _ _ D) ≠ 0 := by
    rw [above]
    exact (map_ne_zero_iff _ (algebraMap K _).injective).mpr nz
  have eq : π z = T.map g := (u.eq ne (a := z) (b := z')
    (fun s => by rw [act,← ht,act'])).trans q
  rw [eq]
  exact puncture fg size T u onto b hp hl o hr nz C a deg (v := v) (w := w) rfl ⟨i,l⟩

end CurveMap

open Lean in
run_cmd do
  for name in [``CurveMap.images, ``CurveMap.puncture, ``CurveMap.puncture_of_curve] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
