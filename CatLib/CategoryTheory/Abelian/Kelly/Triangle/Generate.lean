/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:08:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.Sums


/-! # Producing a finite family of generators from the two bounds
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Triangle
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

open CatLib.Kelly.Finite

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

attribute [local instance] action


/-- Lift finitely many generators of the image of a linear map. -/
theorem supplements {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (p : M →ₗ[k] N) [Module.Finite k (LinearMap.range p)] :
    ∃ (n : ℕ) (b : Fin n → M), ∀ L : Submodule k M, LinearMap.ker p ≤ L →
      (∀ i, b i ∈ L) → L = ⊤ := by
  obtain ⟨n,y,hy⟩ := Module.Finite.exists_fin (R := k) (M := LinearMap.range p)
  choose b hb using fun i => (y i).property
  refine ⟨n,b,fun L hL hb' => top_unique fun x _ => ?_⟩
  have e : ⊤ ≤ L.map p.rangeRestrict := by
    rw [← hy]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,hb' i,Subtype.ext (hb i)⟩
  obtain ⟨a,ha,h⟩ := e (show p.rangeRestrict x ∈ (⊤ : Submodule k (LinearMap.range p)) from Submodule.mem_top)
  have ee : p a = p x := congrArg Subtype.val h
  have : x-a ∈ L := hL (LinearMap.mem_ker.mpr (by rw [map_sub,ee,sub_self]))
  simpa using L.add_mem this ha

variable {M N : V k R}
theorem Bounded.generators [IsNoetherianRing k] (h : Bounded M) :
    ∃ (n m : ℕ) (a : Fin n → (A k R ⟶ M)) (b : Fin m → (B k R ⟶ M)),
    ∀ {N : V k R} (f : M ⟶ N), (∀ i, a i ≫ f = 0) → (∀ i, b i ≫ f = 0) → f = 0 := by
  have := h.finite
  obtain ⟨Z,_,p,hp⟩ := h.bound
  obtain ⟨n,a,ha⟩ := Module.Finite.exists_fin (R := R) (M := A k R ⟶ M)
  obtain ⟨m,b,hb⟩ := supplements p
  refine ⟨n,m,a,b,fun {N} f h₁ h₂ => ?_⟩
  have e : (atTarget f).ker = ⊤ := by
    apply top_unique
    rw [← ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h₁ i
  have zero (a : A k R ⟶ M) : a ≫ f = 0 :=
    DFunLike.congr_fun (LinearMap.ker_eq_top.mp e) a
  have e' : (Linear.rightComp k (B k R) f).ker = ⊤ := by
    apply hb _ _ h₂
    intro x hx
    obtain ⟨t,rfl⟩ := hp x hx
    exact show (u k R ≫ t) ≫ f = 0 by rw [assoc,zero,comp_zero]
  apply Finite.rep_ext
  rintro (_|_) x
  · rw [comp_zero]
    exact DFunLike.congr_fun (LinearMap.ker_eq_top.mp e') x
  · rw [comp_zero]
    exact zero x

theorem Bounded.fg [IsNoetherianRing k] (h : Bounded M) : FG M := by
  obtain ⟨n,m,a,b,w⟩ := h.generators
  let P := fun _ : ULift.{u} (Fin n) => A k R
  let Q := fun _ : ULift.{u} (Fin m) => B k R
  let t : (⨁ P) ⊞ (⨁ Q) ⟶ M := biprod.desc (biproduct.desc (f := P) fun i => a i.down)
    (biproduct.desc (f := Q) fun i => b i.down)
  refine ⟨_,.two (.sum P fun _ => .single (T k R)) (.sum Q fun _ => .single (S k R)),t,?_⟩
  constructor
  intro N f g e
  apply sub_eq_zero.mp
  have ez : t ≫ (f - g) = 0 := by rw [Preadditive.comp_sub,e,sub_self]
  apply w
  · intro i
    have l := congrArg (biproduct.ι P ⟨i⟩ ≫ biprod.inl ≫ ·) ez
    simpa only [t,biprod.inl_desc_assoc,biproduct.ι_desc_assoc,comp_zero] using l
  · intro i
    have r := congrArg (biproduct.ι Q ⟨i⟩ ≫ biprod.inr ≫ ·) ez
    simpa only [t,biprod.inr_desc_assoc,biproduct.ι_desc_assoc,comp_zero] using r

variable (k R) [IsNoetherianRing k] [IsNoetherianRing R]

theorem coherent : Coherent k (Vertex k R) :=
  fun _ _ p q f => ((bounded p).kernel (bounded q) f).fg

/-- Both coefficient rings are only assumed Noetherian. The algebra
may have infinite rank over the base. -/
theorem abelian : Nonempty (Abelian (FiniteClosure k (Vertex k R))) :=
  (coherent k R).abelian

end CatLib.Kelly.Triangle
