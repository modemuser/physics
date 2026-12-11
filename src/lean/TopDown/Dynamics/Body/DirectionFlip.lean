import Mathlib

/-!
# A ruler for one direction: the flip at a site with a direction (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-038
**Shows:**
- Formalises top-down statements including dwell_sum, XXa, YYa, ZZa, QoQoa, QpQpa.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.DirectionFlip

/-- The dwell between two walks. `P`, `P'` are two walks with "inverses" `Pc`, `P'c` (`P·Pc = ν`);
the turn `X` of the dwell takes each into the other's inverse. Then the loop of two steps plus its
inverse is `2 s² ν + c²·(the loop without dwell plus its inverse)`. No condition on `c`, `s`. -/
theorem dwell_sum {R : Type*} [Ring R] [Algebra ℝ R] (X P P' Pc P'c : R) (ν c s : ℝ)
    (hX : X * X = -1) (h1 : X * P = P'c * X) (h2 : X * P' = Pc * X) (h3 : X * Pc = P' * X)
    (h4 : P * Pc = ν • (1 : R)) (h5 : P'c * P' = ν • (1 : R)) :
    (c • (1 : R) + s • X) * P * (c • (1 : R) - s • X) * P'
        + P'c * (c • (1 : R) + s • X) * Pc * (c • (1 : R) - s • X)
      = (2 * s ^ 2 * ν) • (1 : R) + c ^ 2 • (P * P' + P'c * Pc) := by
  have a1 : P * (X * P') = ν • X := by rw [h2, ← mul_assoc, h4, smul_mul_assoc, one_mul]
  have a3 : X * (P * P') = P'c * (Pc * X) := by rw [← mul_assoc, h1, mul_assoc, h2]
  have a4 : P'c * (X * Pc) = ν • X := by rw [h3, ← mul_assoc, h5, smul_mul_assoc, one_mul]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    mul_assoc, a1, a3, a4, hX, smul_neg]
  module

/-- The five turns: the dwell `X`, the mass flip `Y`, the direction `Z`, and the move's parts across
(`Qo`) and along (`Qp`) the direction, with their rules of signs. -/
structure Gens (R : Type*) [Ring R] [Algebra ℝ R] where
  X : R
  Y : R
  Z : R
  Qo : R
  Qp : R
  qo : ℝ
  qp : ℝ
  XX : X * X = -1
  YY : Y * Y = -1
  ZZ : Z * Z = -1
  QoQo : Qo * Qo = (-(qo ^ 2)) • (1 : R)
  QpQp : Qp * Qp = (-(qp ^ 2)) • (1 : R)
  XY : X * Y = -(Y * X)
  XZ : X * Z = -(Z * X)
  XQp : X * Qp = -(Qp * X)
  XQo : X * Qo = -(Qo * X)
  YZ : Y * Z = Z * Y
  YQp : Y * Qp = -(Qp * Y)
  YQo : Y * Qo = -(Qo * Y)
  ZQp : Z * Qp = -(Qp * Z)
  ZQo : Z * Qo = Qo * Z
  QpQo : Qp * Qo = -(Qo * Qp)

namespace Gens

variable {R : Type*} [Ring R] [Algebra ℝ R] (G : Gens R)

theorem XXa (w : R) : G.X * (G.X * w) = -w := by rw [← mul_assoc, G.XX, neg_mul, one_mul]
theorem YYa (w : R) : G.Y * (G.Y * w) = -w := by rw [← mul_assoc, G.YY, neg_mul, one_mul]
theorem ZZa (w : R) : G.Z * (G.Z * w) = -w := by rw [← mul_assoc, G.ZZ, neg_mul, one_mul]
theorem QoQoa (w : R) : G.Qo * (G.Qo * w) = (-(G.qo ^ 2)) • w := by
  rw [← mul_assoc, G.QoQo, smul_mul_assoc, one_mul]
theorem QpQpa (w : R) : G.Qp * (G.Qp * w) = (-(G.qp ^ 2)) • w := by
  rw [← mul_assoc, G.QpQp, smul_mul_assoc, one_mul]
theorem XYa (w : R) : G.X * (G.Y * w) = -(G.Y * (G.X * w)) := by
  rw [← mul_assoc, G.XY, neg_mul, mul_assoc]
theorem XZa (w : R) : G.X * (G.Z * w) = -(G.Z * (G.X * w)) := by
  rw [← mul_assoc, G.XZ, neg_mul, mul_assoc]
theorem XQpa (w : R) : G.X * (G.Qp * w) = -(G.Qp * (G.X * w)) := by
  rw [← mul_assoc, G.XQp, neg_mul, mul_assoc]
theorem XQoa (w : R) : G.X * (G.Qo * w) = -(G.Qo * (G.X * w)) := by
  rw [← mul_assoc, G.XQo, neg_mul, mul_assoc]
theorem YZa (w : R) : G.Y * (G.Z * w) = G.Z * (G.Y * w) := by
  rw [← mul_assoc, G.YZ, mul_assoc]
theorem YQpa (w : R) : G.Y * (G.Qp * w) = -(G.Qp * (G.Y * w)) := by
  rw [← mul_assoc, G.YQp, neg_mul, mul_assoc]
theorem YQoa (w : R) : G.Y * (G.Qo * w) = -(G.Qo * (G.Y * w)) := by
  rw [← mul_assoc, G.YQo, neg_mul, mul_assoc]
theorem ZQpa (w : R) : G.Z * (G.Qp * w) = -(G.Qp * (G.Z * w)) := by
  rw [← mul_assoc, G.ZQp, neg_mul, mul_assoc]
theorem ZQoa (w : R) : G.Z * (G.Qo * w) = G.Qo * (G.Z * w) := by
  rw [← mul_assoc, G.ZQo, mul_assoc]
theorem QpQoa (w : R) : G.Qp * (G.Qo * w) = -(G.Qo * (G.Qp * w)) := by
  rw [← mul_assoc, G.QpQo, neg_mul, mul_assoc]

/-- Sort every product of the five turns into the order `Qo, Qp, Z, Y, X`. -/
macro "sortg" G:term : tactic => `(tactic|
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, mul_neg, neg_mul, neg_neg, smul_neg,
    Gens.XX $G, Gens.YY $G, Gens.ZZ $G, Gens.QoQo $G, Gens.QpQp $G,
    Gens.XY $G, Gens.XZ $G, Gens.XQp $G, Gens.XQo $G, Gens.YZ $G, Gens.YQp $G, Gens.YQo $G,
    Gens.ZQp $G, Gens.ZQo $G, Gens.QpQo $G,
    Gens.XXa $G, Gens.YYa $G, Gens.ZZa $G, Gens.QoQoa $G, Gens.QpQpa $G,
    Gens.XYa $G, Gens.XZa $G, Gens.XQpa $G, Gens.XQoa $G, Gens.YZa $G, Gens.YQpa $G,
    Gens.YQoa $G, Gens.ZQpa $G, Gens.ZQoa $G, Gens.QpQoa $G])

/-- Half the mass flip, and its inverse. -/
def Mh (ch sh : ℝ) : R := ch • (1 : R) - sh • G.Y
def Mht (ch sh : ℝ) : R := ch • (1 : R) + sh • G.Y
/-- The move, and its inverse. -/
def mv (r : ℝ) : R := r • (1 : R) - G.Qo - G.Qp
def mvt (r : ℝ) : R := r • (1 : R) + G.Qo + G.Qp
/-- A flip about the direction, and its inverse. -/
def Fl (f0 f1 : ℝ) : R := f0 • (1 : R) + f1 • G.Z
def Flt (f0 f1 : ℝ) : R := f0 • (1 : R) - f1 • G.Z
/-- The dwell, and its inverse. -/
def Dw (ca sa : ℝ) : R := ca • (1 : R) - sa • G.X
def Dwt (ca sa : ℝ) : R := ca • (1 : R) + sa • G.X
/-- The walk without dwell and direction: half the mass flip, the move, half the mass flip. -/
def S (ch sh r : ℝ) : R := G.Mh ch sh * G.mv r * G.Mh ch sh
def Sc (ch sh r : ℝ) : R := G.Mht ch sh * G.mvt r * G.Mht ch sh

theorem Mh_Mht (ch sh : ℝ) : G.Mh ch sh * G.Mht ch sh = (ch ^ 2 + sh ^ 2) • (1 : R) := by
  simp only [Mh, Mht]; sortg G; module
theorem Mht_Mh (ch sh : ℝ) : G.Mht ch sh * G.Mh ch sh = (ch ^ 2 + sh ^ 2) • (1 : R) := by
  simp only [Mh, Mht]; sortg G; module
theorem mv_mvt (r : ℝ) : G.mv r * G.mvt r = (r ^ 2 + G.qo ^ 2 + G.qp ^ 2) • (1 : R) := by
  simp only [mv, mvt]; sortg G; module
theorem mvt_mv (r : ℝ) : G.mvt r * G.mv r = (r ^ 2 + G.qo ^ 2 + G.qp ^ 2) • (1 : R) := by
  simp only [mv, mvt]; sortg G; module
theorem Fl_Flt (f0 f1 : ℝ) : G.Fl f0 f1 * G.Flt f0 f1 = (f0 ^ 2 + f1 ^ 2) • (1 : R) := by
  simp only [Fl, Flt]; sortg G; module
theorem Flt_Fl (f0 f1 : ℝ) : G.Flt f0 f1 * G.Fl f0 f1 = (f0 ^ 2 + f1 ^ 2) • (1 : R) := by
  simp only [Fl, Flt]; sortg G; module
theorem Dw_Dwt (ca sa : ℝ) : G.Dw ca sa * G.Dwt ca sa = (ca ^ 2 + sa ^ 2) • (1 : R) := by
  simp only [Dw, Dwt]; sortg G; module
theorem Dwt_Dw (ca sa : ℝ) : G.Dwt ca sa * G.Dw ca sa = (ca ^ 2 + sa ^ 2) • (1 : R) := by
  simp only [Dw, Dwt]; sortg G; module

/-- Two half flips about the direction are one whole flip. -/
theorem Fl_sq (b0 b1 : ℝ) : G.Fl b0 b1 * G.Fl b0 b1 = G.Fl (b0 ^ 2 - b1 ^ 2) (2 * b0 * b1) := by
  simp only [Fl]; sortg G; module
theorem Flt_sq (b0 b1 : ℝ) :
    G.Flt b0 b1 * G.Flt b0 b1 = G.Flt (b0 ^ 2 - b1 ^ 2) (2 * b0 * b1) := by
  simp only [Flt]; sortg G; module

/-- The dwell's turn takes the walk into its inverse, and a flip about the direction likewise. -/
theorem X_S (ch sh r : ℝ) : G.X * G.S ch sh r = G.Sc ch sh r * G.X := by
  simp only [S, Sc, Mh, Mht, mv, mvt]; sortg G; module
theorem X_Sc (ch sh r : ℝ) : G.X * G.Sc ch sh r = G.S ch sh r * G.X := by
  simp only [S, Sc, Mh, Mht, mv, mvt]; sortg G; module
theorem X_Fl (f0 f1 : ℝ) : G.X * G.Fl f0 f1 = G.Flt f0 f1 * G.X := by
  simp only [Fl, Flt]; sortg G; module
theorem X_Flt (f0 f1 : ℝ) : G.X * G.Flt f0 f1 = G.Fl f0 f1 * G.X := by
  simp only [Fl, Flt]; sortg G; module

/-- **The walk with the direction flip and without the dwell.** Two steps plus their inverse are a
number, for any lengths: with lengths one it is `2 r² cos 2μ − 2 (q_o² + cos 2β · q_p²)`. -/
theorem inner_sum (ch sh r f0 f1 : ℝ) :
    G.S ch sh r * G.Fl f0 f1 * G.S ch sh r * G.Flt f0 f1
        + G.Fl f0 f1 * G.Sc ch sh r * G.Flt f0 f1 * G.Sc ch sh r
      = (2 * (f0 ^ 2 + f1 ^ 2) * r ^ 2 * ((ch ^ 2 - sh ^ 2) ^ 2 - (2 * ch * sh) ^ 2)
          - 2 * ((ch ^ 2 - sh ^ 2) ^ 2 + (2 * ch * sh) ^ 2)
            * ((f0 ^ 2 + f1 ^ 2) * G.qo ^ 2 + (f0 ^ 2 - f1 ^ 2) * G.qp ^ 2)) • (1 : R) := by
  simp only [S, Sc, Mh, Mht, mv, mvt, Fl, Flt]; sortg G; module

/-- **The law of the step with a direction.** `ch, sh` are cosine and sine of half the mass angle,
`b0, b1` of half the direction's angle, `ca, sa` of the dwell's angle, `r` and `qo, qp` the move.
The loop of two steps, read from the dwell (the dwell with one sign; half the direction, the walk,
half the direction; the dwell with the other sign; the same with the direction the other way),
times its inverse is one, and plus its inverse is
`2 − 4 ca² (4 ch² sh² r² + qo² + qp² − 4 b0² b1² qp²)`: that is
`sin² E = cos² a (sin² μ r² + |q|² − sin² β q_p²)`. -/
theorem direction_law (ch sh b0 b1 ca sa r : ℝ) (hh : ch ^ 2 + sh ^ 2 = 1)
    (hb : b0 ^ 2 + b1 ^ 2 = 1) (ha : ca ^ 2 + sa ^ 2 = 1) (hm : r ^ 2 + G.qo ^ 2 + G.qp ^ 2 = 1) :
    let P : R := G.Flt b0 b1 * G.S ch sh r * G.Fl b0 b1
    let P' : R := G.Fl b0 b1 * G.S ch sh r * G.Flt b0 b1
    let Pc : R := G.Flt b0 b1 * G.Sc ch sh r * G.Fl b0 b1
    let P'c : R := G.Fl b0 b1 * G.Sc ch sh r * G.Flt b0 b1
    let T : R := G.Dwt ca sa * P * G.Dw ca sa * P'
    let Tc : R := P'c * G.Dwt ca sa * Pc * G.Dw ca sa
    T * Tc = 1 ∧
    T + Tc = (2 - 4 * ca ^ 2 * (4 * ch ^ 2 * sh ^ 2 * r ^ 2 + G.qo ^ 2 + G.qp ^ 2
        - 4 * b0 ^ 2 * b1 ^ 2 * G.qp ^ 2)) • (1 : R) := by
  intro P P' Pc P'c T Tc
  -- the factors are inverses
  have eB : G.Fl b0 b1 * G.Flt b0 b1 = 1 := by rw [G.Fl_Flt, hb, one_smul]
  have eBt : G.Flt b0 b1 * G.Fl b0 b1 = 1 := by rw [G.Flt_Fl, hb, one_smul]
  have eD : G.Dw ca sa * G.Dwt ca sa = 1 := by rw [G.Dw_Dwt, ha, one_smul]
  have eS : G.S ch sh r * G.Sc ch sh r = 1 := by
    have e1 : G.Mh ch sh * G.Mht ch sh = 1 := by rw [G.Mh_Mht, hh, one_smul]
    have e2 : G.mv r * G.mvt r = 1 := by rw [G.mv_mvt, hm, one_smul]
    calc G.S ch sh r * G.Sc ch sh r
        = G.Mh ch sh * (G.mv r * ((G.Mh ch sh * G.Mht ch sh) * (G.mvt r * G.Mht ch sh))) := by
          simp only [S, Sc, mul_assoc]
      _ = 1 := by rw [e1, one_mul, ← mul_assoc (G.mv r), e2, one_mul, e1]
  have eSc : G.Sc ch sh r * G.S ch sh r = 1 := by
    have e1 : G.Mht ch sh * G.Mh ch sh = 1 := by rw [G.Mht_Mh, hh, one_smul]
    have e2 : G.mvt r * G.mv r = 1 := by rw [G.mvt_mv, hm, one_smul]
    calc G.Sc ch sh r * G.S ch sh r
        = G.Mht ch sh * (G.mvt r * ((G.Mht ch sh * G.Mh ch sh) * (G.mv r * G.Mh ch sh))) := by
          simp only [S, Sc, mul_assoc]
      _ = 1 := by rw [e1, one_mul, ← mul_assoc (G.mvt r), e2, one_mul, e1]
  have hPPc : P * Pc = 1 := by
    calc P * Pc = G.Flt b0 b1 * (G.S ch sh r * ((G.Fl b0 b1 * G.Flt b0 b1)
          * (G.Sc ch sh r * G.Fl b0 b1))) := by simp only [P, Pc, mul_assoc]
      _ = 1 := by rw [eB, one_mul, ← mul_assoc (G.S ch sh r), eS, one_mul, eBt]
  have hP'P'c : P' * P'c = 1 := by
    calc P' * P'c = G.Fl b0 b1 * (G.S ch sh r * ((G.Flt b0 b1 * G.Fl b0 b1)
          * (G.Sc ch sh r * G.Flt b0 b1))) := by simp only [P', P'c, mul_assoc]
      _ = 1 := by rw [eBt, one_mul, ← mul_assoc (G.S ch sh r), eS, one_mul, eB]
  have hP'cP' : P'c * P' = 1 := by
    calc P'c * P' = G.Fl b0 b1 * (G.Sc ch sh r * ((G.Flt b0 b1 * G.Fl b0 b1)
          * (G.S ch sh r * G.Flt b0 b1))) := by simp only [P', P'c, mul_assoc]
      _ = 1 := by rw [eBt, one_mul, ← mul_assoc (G.Sc ch sh r), eSc, one_mul, eB]
  -- the dwell's turn takes each walk into the other's inverse
  have h1 : G.X * P = P'c * G.X := by
    calc G.X * P = (G.X * G.Flt b0 b1) * G.S ch sh r * G.Fl b0 b1 := by simp only [P, mul_assoc]
      _ = G.Fl b0 b1 * (G.X * G.S ch sh r) * G.Fl b0 b1 := by rw [G.X_Flt]; simp only [mul_assoc]
      _ = G.Fl b0 b1 * G.Sc ch sh r * (G.X * G.Fl b0 b1) := by rw [G.X_S]; simp only [mul_assoc]
      _ = P'c * G.X := by rw [G.X_Fl]; simp only [P'c, mul_assoc]
  have h2 : G.X * P' = Pc * G.X := by
    calc G.X * P' = (G.X * G.Fl b0 b1) * G.S ch sh r * G.Flt b0 b1 := by simp only [P', mul_assoc]
      _ = G.Flt b0 b1 * (G.X * G.S ch sh r) * G.Flt b0 b1 := by rw [G.X_Fl]; simp only [mul_assoc]
      _ = G.Flt b0 b1 * G.Sc ch sh r * (G.X * G.Flt b0 b1) := by rw [G.X_S]; simp only [mul_assoc]
      _ = Pc * G.X := by rw [G.X_Flt]; simp only [Pc, mul_assoc]
  have h3 : G.X * Pc = P' * G.X := by
    calc G.X * Pc = (G.X * G.Flt b0 b1) * G.Sc ch sh r * G.Fl b0 b1 := by simp only [Pc, mul_assoc]
      _ = G.Fl b0 b1 * (G.X * G.Sc ch sh r) * G.Fl b0 b1 := by rw [G.X_Flt]; simp only [mul_assoc]
      _ = G.Fl b0 b1 * G.S ch sh r * (G.X * G.Fl b0 b1) := by rw [G.X_Sc]; simp only [mul_assoc]
      _ = P' * G.X := by rw [G.X_Fl]; simp only [P', mul_assoc]
  -- the loop without the dwell
  have hin := G.inner_sum ch sh r (b0 ^ 2 - b1 ^ 2) (2 * b0 * b1)
  rw [← G.Fl_sq, ← G.Flt_sq] at hin
  have hPi : P * P' + P'c * Pc
      = G.Flt b0 b1 * (G.S ch sh r * (G.Fl b0 b1 * G.Fl b0 b1) * G.S ch sh r
            * (G.Flt b0 b1 * G.Flt b0 b1)
          + (G.Fl b0 b1 * G.Fl b0 b1) * G.Sc ch sh r * (G.Flt b0 b1 * G.Flt b0 b1)
            * G.Sc ch sh r) * G.Fl b0 b1 := by
    have eBt' : ∀ w : R, G.Flt b0 b1 * (G.Fl b0 b1 * w) = w := fun w => by
      rw [← mul_assoc, eBt, one_mul]
    simp only [P, P', Pc, P'c, mul_add, add_mul, mul_assoc, eBt, eBt', mul_one]
  rw [hin, mul_smul_comm, mul_one, smul_mul_assoc, eBt] at hPi
  have hsum := dwell_sum G.X P P' Pc P'c 1 ca sa G.XX h1 h2 h3
    (by rw [hPPc, one_smul]) (by rw [hP'cP', one_smul])
  have hκ : 2 * sa ^ 2 * 1 + ca ^ 2 * (2 * ((b0 ^ 2 - b1 ^ 2) ^ 2 + (2 * b0 * b1) ^ 2) * r ^ 2
        * ((ch ^ 2 - sh ^ 2) ^ 2 - (2 * ch * sh) ^ 2)
        - 2 * ((ch ^ 2 - sh ^ 2) ^ 2 + (2 * ch * sh) ^ 2)
          * (((b0 ^ 2 - b1 ^ 2) ^ 2 + (2 * b0 * b1) ^ 2) * G.qo ^ 2
            + ((b0 ^ 2 - b1 ^ 2) ^ 2 - (2 * b0 * b1) ^ 2) * G.qp ^ 2))
      = 2 - 4 * ca ^ 2 * (4 * ch ^ 2 * sh ^ 2 * r ^ 2 + G.qo ^ 2 + G.qp ^ 2
        - 4 * b0 ^ 2 * b1 ^ 2 * G.qp ^ 2) := by
    linear_combination 2 * ha
      + (-2 * ca ^ 2 * (b0 ^ 4 * ch ^ 2 * G.qo ^ 2 + b0 ^ 4 * ch ^ 2 * G.qp ^ 2
          + 7 * b0 ^ 4 * ch ^ 2 * r ^ 2 + b0 ^ 4 * G.qo ^ 2 * sh ^ 2 + b0 ^ 4 * G.qo ^ 2
          + b0 ^ 4 * G.qp ^ 2 * sh ^ 2 + b0 ^ 4 * G.qp ^ 2 - b0 ^ 4 * r ^ 2 * sh ^ 2
          - b0 ^ 4 * r ^ 2 + 2 * b0 ^ 2 * b1 ^ 2 * ch ^ 2 * G.qo ^ 2
          - 6 * b0 ^ 2 * b1 ^ 2 * ch ^ 2 * G.qp ^ 2 + 14 * b0 ^ 2 * b1 ^ 2 * ch ^ 2 * r ^ 2
          + 2 * b0 ^ 2 * b1 ^ 2 * G.qo ^ 2 * sh ^ 2 + 2 * b0 ^ 2 * b1 ^ 2 * G.qo ^ 2
          - 6 * b0 ^ 2 * b1 ^ 2 * G.qp ^ 2 * sh ^ 2 - 6 * b0 ^ 2 * b1 ^ 2 * G.qp ^ 2
          - 2 * b0 ^ 2 * b1 ^ 2 * r ^ 2 * sh ^ 2 - 2 * b0 ^ 2 * b1 ^ 2 * r ^ 2
          + b1 ^ 4 * ch ^ 2 * G.qo ^ 2 + b1 ^ 4 * ch ^ 2 * G.qp ^ 2 + 7 * b1 ^ 4 * ch ^ 2 * r ^ 2
          + b1 ^ 4 * G.qo ^ 2 * sh ^ 2 + b1 ^ 4 * G.qo ^ 2 + b1 ^ 4 * G.qp ^ 2 * sh ^ 2
          + b1 ^ 4 * G.qp ^ 2 - b1 ^ 4 * r ^ 2 * sh ^ 2 - b1 ^ 4 * r ^ 2
          - 8 * ch ^ 2 * r ^ 2)) * hh
      + (2 * ca ^ 2 * (b0 ^ 2 + b1 ^ 2 + 1)
          * (8 * ch ^ 4 * r ^ 2 - 8 * ch ^ 2 * r ^ 2 - G.qo ^ 2 - G.qp ^ 2 + r ^ 2)) * hb
      + (2 * ca ^ 2) * hm
  refine ⟨?_, ?_⟩
  · calc T * Tc = G.Dwt ca sa * (P * (G.Dw ca sa * ((P' * P'c) * (G.Dwt ca sa
          * (Pc * G.Dw ca sa))))) := by simp only [T, Tc, mul_assoc]
      _ = G.Dwt ca sa * (P * (Pc * G.Dw ca sa)) := by
          rw [hP'P'c, one_mul, ← mul_assoc (G.Dw ca sa), eD, one_mul]
      _ = 1 := by rw [← mul_assoc P, hPPc, one_mul, G.Dwt_Dw, ha, one_smul]
  · have : T + Tc = (2 * sa ^ 2 * 1) • (1 : R) + ca ^ 2 • (P * P' + P'c * Pc) := hsum
    rw [this, hPi, smul_smul, ← add_smul, hκ]

end Gens

/-- **The field's weights with the sign of the parity.** If the mean is taken with weights `1 + δ`
at one step and `1 − δ` at the next, the two together are the square of the plain sum minus the
square of the sum weighted by `δ`. With `δ = e·b` on the eight links this is
`cos² ω = ccc² + (b·∇ccc)²`: a ruler for the direction `b`. -/
theorem signed_weights {ι : Type*} (s : Finset ι) (δ z : ι → ℂ) :
    (∑ e ∈ s, (1 + δ e) * z e) * (∑ e ∈ s, (1 - δ e) * z e)
      = (∑ e ∈ s, z e) ^ 2 - (∑ e ∈ s, δ e * z e) ^ 2 := by
  simp only [add_mul, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **A number on each link cannot hold a difference between the axes.** If every link's direction
has `a² = b² = c² = 1` (the eight links of the lattice), then for any weights the sum of
`w·(link·k)²` has the same coefficient on `k₁²`, `k₂²`, `k₃²`: only the trace and the three
products `k₁k₂`, `k₁k₃`, `k₂k₃`. -/
theorem links_no_difference {ι : Type*} (s : Finset ι) (w a b c : ι → ℝ) (k1 k2 k3 : ℝ)
    (ha : ∀ e ∈ s, a e ^ 2 = 1) (hb : ∀ e ∈ s, b e ^ 2 = 1) (hc : ∀ e ∈ s, c e ^ 2 = 1) :
    ∑ e ∈ s, w e * (a e * k1 + b e * k2 + c e * k3) ^ 2
      = (∑ e ∈ s, w e) * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)
        + 2 * ((∑ e ∈ s, w e * (a e * b e)) * (k1 * k2) + (∑ e ∈ s, w e * (a e * c e)) * (k1 * k3)
          + (∑ e ∈ s, w e * (b e * c e)) * (k2 * k3)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  linear_combination (w e * k1 ^ 2) * ha e he + (w e * k2 ^ 2) * hb e he
    + (w e * k3 ^ 2) * hc e he

/-! ## Every ruler by direction: a pair of quaternion turns, without the dwell

The body written on the two signs of the mass flip: a pair of quaternions `(x₊, x₋)`. The move mixes
the two (`r` and a quaternion `q` with no real part, from the left); the mass flip is a phase from
the right, `ε̄` on one sign and `ε` on the other; and a turn of the spin on each sign is a quaternion
from the left, `ρ₊` and `ρ₋`, taken with the sign of the parity (`ρ` at one step, its conjugate at
the next). This is the same body in another basis (by hand; checked against the 4×4 matrices in
`sims/run1077`, `sims/run1078`). -/

section Pair

open Quaternion

/-- The move on the pair, and the same with `q` reversed (its inverse when `r² + |q|² = 1`). -/
def mvq (r : ℝ) (q : ℍ[ℝ]) (x : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (r • x.1 + q * x.2, r • x.2 + q * x.1)
def mvqc (r : ℝ) (q : ℍ[ℝ]) (x : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (r • x.1 - q * x.2, r • x.2 - q * x.1)
/-- The mass flip (phase `ε` from the right) together with the pair of turns (from the left). -/
def flq (ρp ρm ε : ℍ[ℝ]) (x : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (ρp * x.1 * star ε, ρm * x.2 * ε)
def flqc (ρp ρm ε : ℍ[ℝ]) (x : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (star ρp * x.1 * ε, star ρm * x.2 * star ε)

theorem mvqc_mvq (r : ℝ) (q : ℍ[ℝ]) (hq : q.re = 0) (x : ℍ[ℝ] × ℍ[ℝ]) :
    mvqc r q (mvq r q x) = (r ^ 2 + normSq q) • x := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [mvq, mvqc, hq, Quaternion.normSq_def'] <;> ring

theorem flqc_flq (ρp ρm : ℍ[ℝ]) (c s : ℝ) (x : ℍ[ℝ] × ℍ[ℝ]) :
    flqc ρp ρm ⟨c, s, 0, 0⟩ (flq ρp ρm ⟨c, s, 0, 0⟩ x)
      = (((c ^ 2 + s ^ 2) * normSq ρp) • x.1, ((c ^ 2 + s ^ 2) * normSq ρm) • x.2) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [flq, flqc, Quaternion.normSq_def'] <;> ring

set_option maxHeartbeats 8000000 in
/-- **Two steps with a pair of turns, plus the same factors conjugated in reverse order.** For any
lengths. With `|ρ₊| = |ρ₋|` the last terms vanish and the sum is a number times `x`. -/
theorem pair_sum (r c s : ℝ) (q ρp ρm : ℍ[ℝ]) (hq : q.re = 0) (x : ℍ[ℝ] × ℍ[ℝ]) :
    flq (star ρp) (star ρm) ⟨c, s, 0, 0⟩ (mvq r q (flq ρp ρm ⟨c, s, 0, 0⟩ (mvq r q x)))
      + mvqc r q (flqc ρp ρm ⟨c, s, 0, 0⟩ (mvqc r q (flqc (star ρp) (star ρm) ⟨c, s, 0, 0⟩ x)))
      = ((2 * r ^ 2 * normSq ρp * (c ^ 2 - s ^ 2)
            + 2 * (c ^ 2 + s ^ 2) * (star ρp * q * ρm * q).re) • x.1
          + (r * (normSq ρp - normSq ρm)) • (q * x.2 * (⟨c, -s, 0, 0⟩ * ⟨c, -s, 0, 0⟩)),
         (2 * r ^ 2 * normSq ρm * (c ^ 2 - s ^ 2)
            + 2 * (c ^ 2 + s ^ 2) * (star ρp * q * ρm * q).re) • x.2
          + (r * (normSq ρm - normSq ρp)) • (q * x.1 * (⟨c, s, 0, 0⟩ * ⟨c, s, 0, 0⟩))) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [flq, flqc, mvq, mvqc, hq, Quaternion.normSq_def'] <;> ring

/-- The number in `pair_sum` as a ruler: with `ρ± = a± + n±`,
`Re(ρ̄₊ q ρ₋ q) = −(a₊a₋ − n₊·n₋)|q|² − 2 (n₊·q)(n₋·q)`. -/
theorem pair_ruler (q ρp ρm : ℍ[ℝ]) (hq : q.re = 0) :
    (star ρp * q * ρm * q).re
      = -((ρp.re * ρm.re - (ρp.imI * ρm.imI + ρp.imJ * ρm.imJ + ρp.imK * ρm.imK))
            * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2))
        - 2 * (ρp.imI * q.imI + ρp.imJ * q.imJ + ρp.imK * q.imK)
            * (ρm.imI * q.imI + ρm.imJ * q.imJ + ρm.imK * q.imK) := by
  simp [hq]; ring

/-- **The law with a pair of turns.** With all lengths one (`c² + s² = 1` the mass angle `μ`,
`r² + |q|² = 1` the move, `|ρ₊| = |ρ₋| = 1`), two steps plus their inverse are
`2 − 4 (s² r² + q·K·q)` with
`q·K·q = ½ (1 + a₊a₋ − n₊·n₋) |q|² + (n₊·q)(n₋·q)`:
`sin² E = sin² μ · r² + q·K·q`, a ruler by direction `K`, the thing at rest untouched. -/
theorem pair_law (r c s : ℝ) (q ρp ρm : ℍ[ℝ]) (hq : q.re = 0) (hc : c ^ 2 + s ^ 2 = 1)
    (hm : r ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) = 1)
    (hp : normSq ρp = 1) (hmm : normSq ρm = 1) (x : ℍ[ℝ] × ℍ[ℝ]) :
    flq (star ρp) (star ρm) ⟨c, s, 0, 0⟩ (mvq r q (flq ρp ρm ⟨c, s, 0, 0⟩ (mvq r q x)))
      + mvqc r q (flqc ρp ρm ⟨c, s, 0, 0⟩ (mvqc r q (flqc (star ρp) (star ρm) ⟨c, s, 0, 0⟩ x)))
      = (2 - 4 * (s ^ 2 * r ^ 2
          + ((1 + ρp.re * ρm.re - (ρp.imI * ρm.imI + ρp.imJ * ρm.imJ + ρp.imK * ρm.imK)) / 2
              * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)
            + (ρp.imI * q.imI + ρp.imJ * q.imJ + ρp.imK * q.imK)
              * (ρm.imI * q.imI + ρm.imJ * q.imJ + ρm.imK * q.imK)))) • x := by
  rw [pair_sum r c s q ρp ρm hq x, pair_ruler q ρp ρm hq, hp, hmm, sub_self, mul_zero, zero_smul,
    zero_smul, add_zero, add_zero]
  have key : 2 * r ^ 2 * 1 * (c ^ 2 - s ^ 2) + 2 * (c ^ 2 + s ^ 2)
        * (-((ρp.re * ρm.re - (ρp.imI * ρm.imI + ρp.imJ * ρm.imJ + ρp.imK * ρm.imK))
              * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2))
          - 2 * (ρp.imI * q.imI + ρp.imJ * q.imJ + ρp.imK * q.imK)
              * (ρm.imI * q.imI + ρm.imJ * q.imJ + ρm.imK * q.imK))
      = 2 - 4 * (s ^ 2 * r ^ 2
          + ((1 + ρp.re * ρm.re - (ρp.imI * ρm.imI + ρp.imJ * ρm.imJ + ρp.imK * ρm.imK)) / 2
              * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)
            + (ρp.imI * q.imI + ρp.imJ * q.imJ + ρp.imK * q.imK)
              * (ρm.imI * q.imI + ρm.imJ * q.imJ + ρm.imK * q.imK))) := by
    linear_combination (2 * r ^ 2 - 2 * (ρp.re * ρm.re
        - (ρp.imI * ρm.imI + ρp.imJ * ρm.imJ + ρp.imK * ρm.imK)) * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)
        - 4 * (ρp.imI * q.imI + ρp.imJ * q.imJ + ρp.imK * q.imK)
          * (ρm.imI * q.imI + ρm.imJ * q.imJ + ρm.imK * q.imK)) * hc + 2 * hm
  rw [key]
  rfl

/-- A turn on one sign only is a ruler alike in all directions: `q·K·q = ½ (1 + a) |q|²`, which is
`cos²(A/2) |q|²` for a turn by the angle `A`. -/
theorem pair_alike (a n1 n2 n3 q1 q2 q3 : ℝ) :
    (1 + a * 1 - (n1 * 0 + n2 * 0 + n3 * 0)) / 2 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2)
        + (n1 * q1 + n2 * q2 + n3 * q3) * (0 * q1 + 0 * q2 + 0 * q3)
      = (1 + a) / 2 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := by ring

/-- Opposite turns on the two signs are one direction: `q·K·q = |q|² − (n·q)²` when `a² + |n|² = 1`. -/
theorem pair_one_direction (a n1 n2 n3 q1 q2 q3 : ℝ) (h : a ^ 2 + (n1 ^ 2 + n2 ^ 2 + n3 ^ 2) = 1) :
    (1 + a * a - (n1 * -n1 + n2 * -n2 + n3 * -n3)) / 2 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2)
        + (n1 * q1 + n2 * q2 + n3 * q3) * (-n1 * q1 + -n2 * q2 + -n3 * q3)
      = (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) - (n1 * q1 + n2 * q2 + n3 * q3) ^ 2 := by
  linear_combination ((q1 ^ 2 + q2 ^ 2 + q3 ^ 2) / 2) * h

end Pair

end TopDown.Dynamics.Body.DirectionFlip
