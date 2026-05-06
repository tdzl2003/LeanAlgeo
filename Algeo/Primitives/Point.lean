import Mathlib.Data.Real.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Algeo.Primitives.Basic

namespace Algeo

structure Point where
  x: ℝ
  y: ℝ

namespace Point
  noncomputable def mid(a: Point)(b: Point) : Point :=
    ⟨(a.x+b.x)/2, (a.y+b.y)/2⟩

  noncomputable def add(a: Point)(b: Point): Point :=
    ⟨a.x+b.x, a.y+b.y⟩

  noncomputable def sub(a: Point)(b: Point): Point :=
    ⟨a.x-b.x, a.y-b.y⟩

  noncomputable def neg(a: Point): Point :=
    ⟨-a.x, -a.y⟩

  noncomputable def mul(a: Point)(k: Real): Point :=
    ⟨a.x*k, a.y*k⟩

  noncomputable def sqNorm(a: Point): NNReal :=
    ⟨a.x ^ 2 + a.y ^ 2, by
      apply add_nonneg
      all_goals apply pow_two_nonneg⟩

  noncomputable def hypot(a: Point): NNReal :=
    NNReal.sqrt a.sqNorm



  @[simp]
  instance : Zero Point where
    zero := ⟨0, 0⟩

end Point

@[simp]
noncomputable instance: HAdd Point Point Point where
  hAdd := Point.add

@[simp]
noncomputable instance: HSub Point Point Point where
  hSub := Point.sub

@[simp]
noncomputable instance: Neg Point where
  neg := Point.neg

@[simp]
noncomputable instance: HMul Point Real Point where
  hMul := Point.mul

namespace Point
  @[simp]
  noncomputable def distance(a b: Point): NNReal :=
    (a-b).hypot
  theorem ne_iff_sub_not_eq_zero{a b: Point}:
    a ≠ b ↔ (b-a) ≠ 0 := by
      simp only [HSub.hSub]
      simp only [Point.sub]
      constructor
      . contrapose
        intro h
        rw [Point.mk.injEq] at ⊢ h
        and_intros
        all_goals apply Eq.symm; rw [← sub_eq_zero]; simp only [h]; rfl
      . contrapose
        intro h
        rw [h]
        simp only [sub_self]
        rfl

  open Real

  noncomputable def toRadian (p : Point) : Radian :=
    let ⟨x, y⟩ := p
    if x = 0 then
      if y < 0 then
        (-π/2: ℝ)
      else if y > 0 then
        (π/2: ℝ)
      else 0
    else if x > 0 then
      (arctan (y/x)) + π
    else
      arctan (y/x)

  theorem hypot_pow_two_equals_sqNorm{p: Point}: (p.hypot: ℝ)^2 = p.sqNorm := by
    unfold hypot sqNorm
    simp only [coe_sqrt, NNReal.coe_mk]
    apply sq_sqrt
    positivity

end Point

def NZPoint := {p: Point // p ≠ 0}

namespace Point
  noncomputable def ne_sub{a b: Point}(hne: b≠a): NZPoint :=
    ⟨a-b, by exact Point.ne_iff_sub_not_eq_zero.mp hne⟩

  noncomputable def ne_sub1{a b: Point}(hne: a≠b): NZPoint :=
    ⟨a-b, by
      apply Point.ne_iff_sub_not_eq_zero.mp
      exact Ne.symm hne⟩
end Point

def Direction := {p: Point // p.sqNorm = 1}

namespace NZPoint
  noncomputable def sqNorm_pos(p: NZPoint): p.val.sqNorm > 0 := by
    let ⟨p, hp⟩:= p
    simp only [Point.sqNorm, gt_iff_lt]
    by_contra h; apply hp
    simp only [not_lt, nonpos_iff_eq_zero, ← NNReal.coe_eq_zero, NNReal.coe_mk] at h
    rw [Point.mk.injEq, show Point.x 0 = 0 by rfl, show Point.y 0 = 0 by rfl]
    rw [add_eq_zero_iff_of_nonneg] at h
    and_intros
    . apply eq_zero_of_pow_eq_zero h.1
    . apply eq_zero_of_pow_eq_zero h.2
    all_goals apply pow_two_nonneg

  noncomputable def toDirection(p: NZPoint): Direction :=
    let length := p.val.hypot.toReal
    let retp := p.val * (1 / length)
    ⟨retp, by
      simp only [retp, Point.sqNorm, HMul.hMul]
      simp only [Point.mul]
      apply NNReal.eq
      simp only [ne_eq, NNReal.coe_mk, NNReal.coe_one]
      rw [mul_pow, div_pow, one_pow, mul_pow, div_pow, one_pow]
      unfold length
      rw [Point.hypot_pow_two_equals_sqNorm, ← add_mul]
      rw [show (p.val.x ^ 2 + p.val.y ^ 2 = p.val.sqNorm) by
        simp only [ne_eq, Point.sqNorm, NNReal.coe_mk]
      ]
      simp only [mul_one_div, ne_eq, div_self_eq_one₀]
      have h := p.sqNorm_pos
      positivity
    ⟩

  noncomputable def toRadian(p: NZPoint): Radian :=
    p.val.toRadian
end NZPoint

namespace Direction
  noncomputable def toNZPoint(d: Direction): NZPoint :=
    ⟨d.val, by
      have h := d.property
      intro hz
      rw [hz] at h
      simp only [Point.sqNorm, ← NNReal.coe_inj, NNReal.coe_mk, NNReal.coe_one] at h
      rw [show Point.x 0 = 0 by rfl, show Point.y 0 = 0 by rfl] at h
      linarith
    ⟩
end Direction


namespace Radian
  noncomputable def toDirection(r: Radian): Direction :=
    ⟨⟨r.cos, r.sin⟩, by
      simp only [Point.sqNorm, Real.Angle.cos_sq_add_sin_sq, NNReal.mk_one]
      rfl
    ⟩

  noncomputable def toNZPoint(r: Radian): NZPoint :=
    r.toDirection.toNZPoint

end Radian


end Algeo
