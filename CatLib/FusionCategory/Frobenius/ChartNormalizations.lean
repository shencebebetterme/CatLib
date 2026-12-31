/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:08:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalCharts
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Normalization in a finite separable extension of the function field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {F L : IntermediateField k K} {D S : Subring K} {x : K}

def normRing (D : Subring K) (L : IntermediateField k K) : Subring K :=
  L.toSubring ⊓ (integralClosure D K).toSubring

theorem mem_norm : x ∈ normRing D L ↔ x ∈ L ∧ IsIntegral D x := Iff.rfl

theorem integral_mem (h : x ∈ D) : IsIntegral D x :=
  isIntegral_algebraMap (x := (⟨x,h⟩ : D))

theorem norm_base (h : D ≤ L.toSubring) : D ≤ normRing D L :=
  fun _ m => ⟨h m,integral_mem m⟩

theorem norm_root {m : ℕ} (pos : 0 < m) (h : x ∈ L) (z : x^m ∈ normRing D L) :
    x ∈ normRing D L := ⟨h,IsIntegral.of_pow pos z.2⟩

theorem integral_le (sub : D ≤ S) (h : IsIntegral D x) : IsIntegral S x := by
  let _ := (Subring.inclusion sub).toAlgebra
  have : IsScalarTower D S K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.tower_top

theorem norm_le (sub : D ≤ S) : normRing D L ≤ normRing S L :=
  fun _ h => ⟨h.1,integral_le sub h.2⟩

theorem norm_eq (sub : D ≤ S) (int : ∀ x ∈ S, IsIntegral D x) :
    normRing D L = normRing S L := by
  let _ := (Subring.inclusion sub).toAlgebra
  have : IsScalarTower D S K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral D S :=
    ⟨fun x => IsIntegral.tower_bot (show Injective (algebraMap S K) from Subtype.val_injective) (int x x.2)⟩
  exact le_antisymm (norm_le sub) (fun x h => ⟨h.1,isIntegral_trans x h.2⟩)

theorem Normal.finite (h : Normal D F) [Algebra F L] [IsScalarTower F L K]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    ∃ s : Finset K, (↑s : Set K) ⊆ normRing D L ∧
      ∀ x ∈ normRing D L, x ∈ Submodule.span D (↑s : Set K) := by
  let _ := h.embed.toAlgebra
  have := h.fractionRing
  have := h.normal
  have := h.noetherian
  let _ := ((algebraMap F L).comp h.embed).toAlgebra
  have : IsScalarTower D F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower D L K := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact IsScalarTower.algebraMap_apply F L K (h.embed x)
  have fin := IsIntegralClosure.finite D F L (integralClosure D L)
  let a : integralClosure D L →ₐ[D] K :=
    (IsScalarTower.toAlgHom D L K).comp (integralClosure D L).val
  obtain ⟨s,hs⟩ := fin.fg_top
  refine ⟨s.image a,?_,fun x hx => ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u.val.2,(show IsIntegral D u.val from u.2).algebraMap⟩
  let b : L := ⟨x,hx.1⟩
  have u : IsIntegral D b := IsIntegral.tower_bot (algebraMap L K).injective hx.2
  rw [Finset.coe_image]
  change x ∈ Submodule.span D (a.toLinearMap '' (s : Set (integralClosure D L)))
  rw [← Submodule.map_span,hs]
  exact Submodule.mem_map.mpr ⟨⟨b,u⟩,Submodule.mem_top,rfl⟩

theorem Normal.invariant (h : Normal D F) {G : Type} [Group G] {ρ : G →* RingAut K}
    (fixed : ∀ x ∈ L, x ∈ invariants ρ → x ∈ F)
    (inv : x ∈ invariants ρ) (m : x ∈ normRing D L) : x ∈ D :=
  h.descends (fixed x m.1 inv) m.2

variable {E : Type} [Fintype E] {a y : E → Kˣ} {i : Choice E} {n m : ℕ}
    (f : Flag k (values a) i n)

theorem Flag.norm_eq_root (pos : 0 < m) (root : ∀ d, y d ^ m = a d) :
    normRing (affine k (values (weight a)) i).toSubring L = normRing (f.rooted y) L := by
  apply norm_eq le_sup_left
  change f.rooted y ≤ (integralClosure (affine k (values (weight a)) i).toSubring K).toSubring
  refine sup_le (fun _ h => integral_mem h) (poly_le (fun _ =>
    integral_mem ((affine k _ i).algebraMap_mem _)) ?_)
  intro j
  apply IsIntegral.of_pow pos
  rw [values,Flag.coord,ratio_power root]
  apply integral_mem
  rw [affine_eq]
  exact f.coords (chart a _ i) j

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
