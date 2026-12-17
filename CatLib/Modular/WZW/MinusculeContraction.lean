/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:30:30 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculePath

/-! # Constructing a minuscule path summand

After each cancellation only the right-hand raising arrows of the
last term remain. All correction terms have a strictly higher degree
on the right, so the coefficient at the initial orbit point is unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.MinusculePath
open DynkinType QuantumGroup QuantumGroup.Lusztig WeightModule
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {t : DynkinType} {k : ℕ} {a b : Weight t k} {hb : b.IsMinuscule}
local notation "D" => t.quantumDatum k
local notation "A" => a.alcoveModule
local notation "M" => b.minusculeModule hb
local notation "U" => WeightModule.tensor (A) (M)

structure Partial (a : Weight t k) {b : Weight t k} (hb : b.IsMinuscule)
    (μ : Fin t.rank → ℤ) (r u : b.Orbit) (x : a.alcoveModule.obj.V)
    (v : (a.alcoveModule.tensor (b.minusculeModule hb)).obj.V) : Prop where
  left : Left a μ (t.dynkinCoordinates u.val) x
  height : t.height (t.dynkinCoordinates r.val) ≤ t.height (t.dynkinCoordinates u.val)
  coeff : rightCoeff a.alcoveModule (b.minusculeModule hb) v r = a.alcoveVector
  proj : (a.alcoveModule.tensor (b.minusculeModule hb)).p.proj μ v = v
  raise : ∀ i n, 0 < n → (a.alcoveModule.tensor (b.minusculeModule hb)).obj.ρ
    (dp (t.quantumDatum k) .pos i n) v =
    x ⊗ₜ[ℂ] (b.minusculeModule hb).obj.ρ (dp (t.quantumDatum k) .pos i n)
      ((b.minusculeModule hb).p.basis u)

namespace Partial
variable {μ : Fin t.rank → ℤ} {r u : b.Orbit} {x : a.alcoveModule.obj.V}
  {v : (a.alcoveModule.tensor (b.minusculeModule hb)).obj.V}
local notation "Z" => t.dynkinCoordinates u.val

theorem start (a : Weight t k) (hb : b.IsMinuscule) (r : b.Orbit) :
    Partial a hb (a.degree + t.dynkinCoordinates r.val) r r a.alcoveVector
      (a.alcoveVector ⊗ₜ[ℂ] (b.minusculeModule hb).p.basis r) := by
  let h := Left.top a (t.dynkinCoordinates r.val)
  refine ⟨h,le_rfl,?_,term_proj hb h,?_⟩
  · rw [rightCoeff_tmul,Module.Basis.repr_self,Finsupp.single_eq_same,one_smul]
  intro i n hn
  rw [term_raise hb h (fun j m hm => a.alcoveVector_highest.killed j m (by omega)) i n hn,
    a.alcoveVector_highest.killed _ _ hn,TensorProduct.zero_tmul,smul_zero,zero_add]

theorem advance (h : Partial a hb μ r u x v) (i : Fin t.rank)
    (hm : μ i = 0 ∨ x = a.alcoveVector ∧ μ = a.degree + (Z) ∧ 0 < a.val i)
    (hi : (Z) i = -1) (hu : ∀ j, (Z) j = -1 → j = i)
    (hs : ∀ j, ((Z) + t.cartan i) j = -1 → (Z) j = 0) :
    ∃ y w, Partial a hb μ r (b.orbitReflect i u) y w := by
  let p := b.orbitReflect i u
  have he : t.dynkinCoordinates p.val = (Z) + t.cartan i := by
    ext l
    rw [b.orbit_coord,hi,neg_one_mul,sub_neg_eq_add,Pi.add_apply]
  have hz : t.dynkinCoordinates p.val i = 1 := by
    rw [he,Pi.add_apply,hi,t.cartan_diag]; decide
  have hl : t.height (t.dynkinCoordinates r.val) < t.height (t.dynkinCoordinates p.val) := by
    rw [he,map_add,t.height_simple]
    exact lt_of_le_of_lt h.height (lt_add_of_pos_right _ (by have := t.d_pos i; positivity))
  have ne : p ≠ r := fun h => hl.ne (by rw [h])
  obtain ⟨y,hL,hy⟩ := h.left.next hm hi he (he.symm ▸ hs)
  have high (l : Fin t.rank) (n : ℕ) (hn : 1 < n) : (A).obj.ρ (dp (D) .pos l n) y = 0 := by
    rw [hy _ _ (by omega),ite_eq_right (by omega)]
  let z : (U).obj.V := y ⊗ₜ[ℂ] (M).p.basis p
  refine ⟨y,v+z,hL,hl.le,?_,?_,?_⟩
  · dsimp only [z]
    rw [map_add,Finsupp.add_apply,h.coeff,rightCoeff_tmul,Module.Basis.repr_self]
    change a.alcoveVector + (Finsupp.single p (1 : ℂ)) r • y = _
    rw [Finsupp.single_eq_of_ne ne.symm,zero_smul,add_zero]
  · dsimp only [z]
    rw [map_add,h.proj,term_proj hb hL]
  intro j n hn
  dsimp only [z]
  rw [map_add,h.raise _ _ hn,term_raise hb hL high _ _ hn,← add_assoc,
    right_raise hb u j n hn,hy _ _ hn]
  by_cases e : j = i ∧ n = 1
  · rcases e with ⟨rfl,rfl⟩
    rw [ite_eq_left ⟨hi,rfl⟩,ite_eq_left ⟨rfl,rfl⟩,hz,TensorProduct.smul_tmul',
      smul_smul,mul_neg,← weight_add,add_neg_cancel,weight_zero,neg_smul,one_smul]
    change x ⊗ₜ[ℂ] (M).p.basis p + -(x ⊗ₜ[ℂ] (M).p.basis p) + _ = _
    rw [add_neg_cancel,zero_add]
  rw [ite_eq_right (fun h' => e ⟨hu _ h'.1,h'.2⟩),ite_eq_right e,
    TensorProduct.tmul_zero,TensorProduct.zero_tmul,smul_zero,zero_add,zero_add]

theorem finish {hk : 1 ≤ k} {c : Weight t (k+1)}
    (h : Partial a hb c.degree r u x v) (hu : ∀ i, (Z) i ≠ -1)
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = c := by
  let N := a.integrableModule ⊗ b.integrableModule
  let g : N.obj ≅ (U) := whiskerLeftIso (A) (b.simpleIsoMinuscule b.realizable hb)
  let w := g.inv.val.hom.hom v
  refine Weight.occurs_of_highest hk c (X := N) (v := w)
    (Weight.gradedHighest_of_killed (X := N) c ?_ ?_ ?_) f e
  · have eq := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (WeightModule.comm g.inv c.degree)) v
    exact eq.trans (congrArg g.inv.val.hom.hom h.proj)
  · intro hz
    have eq : g.hom.val.hom.hom w = v :=
      congrArg (fun l : (U) ⟶ (U) => l.val.hom.hom v) g.inv_hom_id
    have hc := h.coeff
    rw [← eq,hz,map_zero,map_zero,Finsupp.zero_apply] at hc
    exact a.alcoveVector_highest.ne_zero hc.symm
  intro i n hn
  have eq := g.inv.val.comm (dp (D) .pos i n) v
  rw [h.raise i n hn,right_raise hb u i n hn,ite_eq_right (fun he => hu i he.1),
    TensorProduct.tmul_zero,map_zero] at eq
  exact eq.symm

end Partial

theorem Partial.occurs {hk : 1 ≤ k} {c : Weight t (k+1)} {r u : b.Orbit}
    {x : a.alcoveModule.obj.V} {v : (a.alcoveModule.tensor (b.minusculeModule hb)).obj.V}
    (p : Partial a hb c.degree r u x v) (h : MinusculePath t c.degree (t.dynkinCoordinates u.val))
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = c := by
  have go (z : Fin t.rank → ℤ) (hz : MinusculePath t c.degree z) :
      ∀ (u : b.Orbit), t.dynkinCoordinates u.val = z →
        ∀ x v, Partial a hb c.degree r u x v → ∃ j, f j = c := by
    induction hz with
    | top hu =>
      rintro u rfl x v p
      exact p.finish hu f e
    | up i hm hi hu he hs _ ih =>
      rintro u rfl x v p
      rw [he] at hs
      obtain ⟨y,w,g⟩ := p.advance i (Or.inl hm) hi hu hs
      refine ih _ ?_ y w g
      rw [he]
      ext l
      rw [b.orbit_coord,hi,neg_one_mul,sub_neg_eq_add,Pi.add_apply]
  exact go _ h u rfl _ _ p

theorem occurs (hk : 1 ≤ k) (a b : Weight t k) (hb : b.IsMinuscule)
    (c : Weight t (k+1)) (r : b.Orbit) (he : c.degree = a.degree + t.dynkinCoordinates r.val)
    (h : MinusculePath t c.degree (t.dynkinCoordinates r.val))
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = c :=
  Partial.occurs (c := c) (r := r) (u := r) (hb := hb) (he.symm ▸ Partial.start a hb r) h f e

/-- The first left lowering can begin at any positive coordinate. -/
theorem occurs_first (hk : 1 ≤ k) (a b : Weight t k) (hb : b.IsMinuscule)
    (c : Weight t (k+1)) (r : b.Orbit) (z : Fin t.rank → ℤ) (hr : t.dynkinCoordinates r.val = z)
    (he : c.degree = a.degree + z) (i : Fin t.rank) (hi : z i = -1)
    (hu : ∀ j, z j = -1 → j = i) (hs : ∀ j, (z + t.cartan i) j = -1 → z j = 0)
    (h : MinusculePath t c.degree (z + t.cartan i))
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = c := by
  subst z
  have hc : (c.val i : ℤ) = (a.val i : ℤ) + t.dynkinCoordinates r.val i := congrFun he i
  have p := Partial.start a hb r
  rw [← he] at p
  obtain ⟨_,_,q⟩ := p.advance i (Or.inr ⟨rfl,he,by omega⟩) hi hu hs
  refine q.occurs ?_ f e
  have eq : t.dynkinCoordinates (b.orbitReflect i r).val = t.dynkinCoordinates r.val + t.cartan i := by
    ext j
    rw [b.orbit_coord,hi,neg_one_mul,sub_neg_eq_add,Pi.add_apply]
  exact eq.symm ▸ h

end CatLib.WZW.MinusculePath
