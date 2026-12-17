/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:20:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GaugeData

/-! # Gauge action on the braiding blocks of simple objects

Each row transports a slot of the tensor product in the given order
to slots in the opposite order. We use zero padding on inactive slots,
as in the recoupling matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory FusionChannels FusionMultiplicity FusionMultiplicity.Rules Matrix Slots
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) {k R : Type} [Field k] [CommRing R]

abbrev Index (I M : Type) := I × I × I × M × M

def block (x : Index I M → R) (a b c : I) : Matrix M M R :=
  Matrix.of fun i j => x (a,b,c,i,j)

def act (u : N.VertexGauge R) (x : Index I M → R) : Index I M → R
  | (a,b,c,i,j) =>
    ((N.vertexAction R a b c u).val * block x a b c * (N.vertexAction R b a c u).inv) i j

omit [Fintype I] in
theorem block_act (u : N.VertexGauge R) (x : Index I M → R) (a b c : I) :
    block (act N u x) a b c =
      (N.vertexAction R a b c u).val * block x a b c * (N.vertexAction R b a c u).inv := rfl

def data : GaugeData N (Index I M) where
  act := act N
  one x := by
    funext ⟨a,b,c,i,j⟩
    simp [act,block]
  mul u v x := by
    funext ⟨a,b,c,i,j⟩
    simp only [act,block_act,map_mul,Units.val_mul,mul_assoc]
    rfl
  map f u x := by
    funext ⟨a,b,c,i,j⟩
    change f.mapMatrix ((N.vertexAction _ a b c u).val * block x a b c *
        (N.vertexAction _ b a c u).inv) i j =
      ((N.vertexAction _ a b c (mapGauge f u)).val * block (f ∘ x) a b c *
        (N.vertexAction _ b a c (mapGauge f u)).inv) i j
    rw [map_mul,map_mul,← map_vertex,← map_vertex]
    rfl

end CatLib.Frobenius.BraidCoordinates
