/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:47:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicSheets

/-! # Frobenius transport on the sheets of a finite covering. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


open External.Companion External.Companion.Weights Module
namespace Chart
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  (D : Chart x G)


variable {D} {α : F →* F} {σ : G →* G}

theorem Returns.same (h : D.Returns α σ) (g : F) (i : D.Sheets) :
    (α g)⁻¹ • i = g⁻¹ • i := by
  have e (b : F) : (↑(α b) : D.Sheets) = ↑b := (QuotientGroup.eq.mpr (h.1 b)).symm
  have a := e (g⁻¹ * D.rep i)
  rwa [map_mul,map_inv,← smul_class,← smul_class,e,rep_class] at a

theorem Returns.steps (h : D.Returns α σ) :
    ∃ (v : G) (k : D.Sheets → G), k D.base = 1 ∧
      ∀ (g : F) (i : D.Sheets), D.step (α g) i * k (g⁻¹ • i) =
        k i * (v * σ (D.step g i) * v⁻¹) := by
  obtain ⟨v,t⟩ := h.2
  let L (i : D.Sheets) : D.sheet := ⟨_,h.1 (D.rep i)⟩
  refine ⟨v,fun i => D.map (L i),?_,?_⟩
  · have b : L D.base = 1 := by
      apply Subtype.ext
      change (D.rep D.base)⁻¹ * α (D.rep D.base) = (1 : F)
      simp
    exact (congrArg D.map b).trans (map_one _)
  intro g i
  let a : D.sheet := ⟨_,D.step_mem g i⟩
  let b : D.sheet := ⟨_,D.step_mem (α g) i⟩
  let m := (L i)⁻¹ * b * L (g⁻¹ • i)
  have e : m.val = α a.val := by
    simp only [m,Subgroup.coe_mul,Subgroup.coe_inv,L,b,a,map_mul,map_inv,h.same]
    group
  change D.map b * D.map (L _) = D.map (L i) * (v * σ (D.map a) * v⁻¹)
  rw [← t a m e,← map_mul,← map_mul]
  apply congrArg D.map
  unfold m
  group

variable {ρ : Representation ℂ G V}

def diagonal (ρ : Representation ℂ G V) (k : D.Sheets → G) (u : End ℂ V) :
    End ℂ (D.Sheets → V) :=
  LinearMap.pi fun i => (ρ (k i) * u) ∘ₗ LinearMap.proj i

theorem diagonal_apply (k : D.Sheets → G) (u : End ℂ V) (w : D.Sheets → V)
    (i : D.Sheets) : diagonal ρ k u w i = ρ (k i) (u (w i)) := rfl

theorem diagonal_single {k : D.Sheets → G} (b : k D.base = 1)
    {u : End ℂ V} {z : V} (a : u z = z) :
    diagonal ρ k u (Pi.single D.base z) = Pi.single D.base z := by
  funext i
  rw [diagonal_apply]
  by_cases e : i = D.base
  · subst i
    rw [b,map_one,Pi.single_eq_same,a]
    rfl
  rw [Pi.single_eq_of_ne e,map_zero,map_zero]

theorem diagonal_det [FiniteDimensional ℂ V] {u : End ℂ V} (k : D.Sheets → G)
    (d : ∀ g, ‖LinearMap.det (ρ g)‖ = 1) (e : ‖LinearMap.det u‖ = 1) :
    ‖LinearMap.det (diagonal ρ k u)‖ = 1 := by
  let _ := Fintype.ofFinite D.Sheets
  unfold diagonal
  rw [LinearMap.det_pi,norm_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_mul,norm_mul,d,e,one_mul]

theorem diagonal_action {k : D.Sheets → G} {v : G} {u : End ℂ V}
    (r : D.Returns α σ)
    (b : ∀ (g : F) (i : D.Sheets), D.step (α g) i * k (g⁻¹ • i) =
      k i * (v * σ (D.step g i) * v⁻¹))
    (h : ∀ g, u * ρ g = ρ (v * σ g * v⁻¹) * u)
    (g : F) :
    diagonal ρ k u * D.action ρ g = D.action ρ (α g) * diagonal ρ k u := by
  apply LinearMap.ext
  intro w
  funext i
  rw [End.mul_apply,End.mul_apply,diagonal_apply,at_sheet,at_sheet,r.same,
    diagonal_apply,← End.mul_apply u,h,End.mul_apply,
    ← End.mul_apply (ρ (D.step _ _)),← End.mul_apply (ρ (k i)),← map_mul,← map_mul,b]

end Chart

end CatLib.Frobenius.Pencil
