/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:32:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConfigurationLocus
public import CatLib.FusionCategory.Frobenius.AnalyticMonodromy

/-! # Analytic covers over the diagonal complement -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

variable {n m : ℕ} {B R G : Type} [CommRing B] [CommRing R] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {D S : Subring R} [Algebra B ℂ]

@[instance_reducible]
def scalarTower (h : Parameters e v D (product n B)) (le : D ≤ S) : Algebra B S :=
  let _ := h.scalars
  ((Subring.inclusion le).comp (algebraMap B D)).toAlgebra

structure Realized (m : ℕ) (e : B →+* R) (v : Fin n → R)
    (ρ : G →* RingAut R) (D S : Subring R) : Prop where
  params : Parameters e v D (product n B)
  layer : OpenLift m ρ D S
  paths : let _ := scalarTower params layer.le; PathConnectedSpace (Point B S)
  cover :
    let _ := params.scalars
    let _ := scalarTower params layer.le
    IsCoveringMap (layer.restrict (B := B) (fun _ => rfl))

namespace Realized

variable (P : Realized m e v ρ D S)

def project :
    let _ := scalarTower P.params P.layer.le
    C(Point B S,Space n) :=
  let _ := P.params.scalars
  let _ := scalarTower P.params P.layer.le
  (⟨config P.params,(config P.params).continuous⟩ : C(Point B D,Space n)).comp (P.layer.restrict (B := B) (fun _ => rfl))

def var (i : Fin n) : S := Subring.inclusion P.layer.le (P.params.var i)

theorem eval :
    let _ := scalarTower P.params P.layer.le
    ∀ (φ : Point B S) (i), (P.project φ).val i = φ.hom (P.var i) := by
  intro _ _ _
  rfl

theorem local_projection : IsLocalHomeomorph P.project := by
  let _ := P.params.scalars
  let _ := scalarTower P.params P.layer.le
  exact (config P.params).isLocalHomeomorph.comp P.cover.isLocalHomeomorph

theorem onto [IsDomain R] : Surjective P.project := by
  let _ := P.params.scalars
  let _ := scalarTower P.params P.layer.le
  exact (config P.params).surjective.comp (P.layer.onto (B := B) (fun _ => rfl))

theorem orbit :
    let _ := scalarTower P.params P.layer.le
    ∀ φ ψ : Point B S, P.project φ = P.project ψ ↔
      ∃ g : P.layer.group, ∀ a, ψ.hom (g.val a) = φ.hom a := by
  let _ := P.params.scalars
  let _ := scalarTower P.params P.layer.le
  intro _ φ ψ
  exact (config P.params).injective.eq_iff.trans (P.layer.orbit (B := B) (fun _ => rfl) φ ψ)

end Realized
end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
