module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

@[expose] public section

namespace Mathoverflow459259

noncomputable def thetaNull00 (w : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * n + 1)) ^ 2

noncomputable def thetaNull01 (w : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2

noncomputable def thetaNull10 (w : ℝ) : ℝ :=
  2 * w ^ ((1 : ℝ) / 4) * ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * (n + 1))) ^ 2

noncomputable def ellipticF (φ k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..φ, 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

noncomputable def ellipticNome (k : ℝ) : ℝ :=
  Real.exp (-Real.pi * ellipticK (Real.sqrt (1 - k ^ 2)) / ellipticK k)

noncomputable def jacobiAm (u k : ℝ) : ℝ :=
  sInf {φ : ℝ | u ≤ ellipticF φ k}

noncomputable def jacobiSn (u k : ℝ) : ℝ :=
  Real.sin (sInf {φ : ℝ | u ≤ ellipticF φ k})

noncomputable def jacobiCn (u k : ℝ) : ℝ :=
  Real.cos (sInf {φ : ℝ | u ≤ ellipticF φ k})

noncomputable def jacobiDn (u k : ℝ) : ℝ :=
  Real.sqrt (1 - k ^ 2 * jacobiSn u k ^ 2)

noncomputable def jacobiSc (u k : ℝ) : ℝ :=
  jacobiSn u k / jacobiCn u k

inductive JacobiFunc : Type
  | sn : JacobiFunc
  | cn : JacobiFunc
  | dn : JacobiFunc
  | ns : JacobiFunc
  | nc : JacobiFunc
  | nd : JacobiFunc
  | sc : JacobiFunc
  | cs : JacobiFunc
  | sd : JacobiFunc
  | ds : JacobiFunc
  | cd : JacobiFunc
  | dc : JacobiFunc

noncomputable def JacobiFunc.eval : JacobiFunc → ℝ → ℝ → ℝ
  | .sn, u, k => jacobiSn u k
  | .cn, u, k => jacobiCn u k
  | .dn, u, k => jacobiDn u k
  | .ns, u, k => 1 / jacobiSn u k
  | .nc, u, k => 1 / jacobiCn u k
  | .nd, u, k => 1 / jacobiDn u k
  | .sc, u, k => jacobiSn u k / jacobiCn u k
  | .cs, u, k => jacobiCn u k / jacobiSn u k
  | .sd, u, k => jacobiSn u k / jacobiDn u k
  | .ds, u, k => jacobiDn u k / jacobiSn u k
  | .cd, u, k => jacobiCn u k / jacobiDn u k
  | .dc, u, k => jacobiDn u k / jacobiCn u k

def JacobiFunc.HasNoPole : JacobiFunc → ℤ → ℕ → Prop
  | .ns, a, b => ¬ (b = 1 ∧ Even a)
  | .cs, a, b => ¬ (b = 1 ∧ Even a)
  | .ds, a, b => ¬ (b = 1 ∧ Even a)
  | .nc, a, b => ¬ (b = 1 ∧ Odd a)
  | .sc, a, b => ¬ (b = 1 ∧ Odd a)
  | .dc, a, b => ¬ (b = 1 ∧ Odd a)
  | _, _, _ => True

def IsAdmissibleSn (a : ℤ) (b : ℕ) : Prop :=
  b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ (b = 5 ∧ Odd a)

def IsAdmissibleCn (a : ℤ) (b : ℕ) : Prop :=
  b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ (b = 5 ∧ Even a)

def IsAdmissibleDn (b : ℕ) : Prop :=
  b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 12

def IsAdmissibleSc (b : ℕ) : Prop :=
  b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6 ∨ b = 12

def JacobiFunc.IsAdmissible : JacobiFunc → ℤ → ℕ → Prop
  | .sn, a, b => IsAdmissibleSn a b
  | .ns, a, b => IsAdmissibleSn a b
  | .sd, a, b => IsAdmissibleSn a b
  | .ds, a, b => IsAdmissibleSn a b
  | .cn, a, b => IsAdmissibleCn a b
  | .nc, a, b => IsAdmissibleCn a b
  | .cd, a, b => IsAdmissibleCn a b
  | .dc, a, b => IsAdmissibleCn a b
  | .dn, _, b => IsAdmissibleDn b
  | .nd, _, b => IsAdmissibleDn b
  | .sc, _, b => IsAdmissibleSc b
  | .cs, _, b => IsAdmissibleSc b

def JacobiFunc.IsRatAdmissible : JacobiFunc → ℤ → ℕ → Prop
  | .sn, a, b => b = 1 ∨ (b = 3 ∧ Odd a)
  | .ns, a, b => b = 1 ∨ (b = 3 ∧ Odd a)
  | .sd, a, b => b = 1 ∨ (b = 3 ∧ Odd a)
  | .ds, a, b => b = 1 ∨ (b = 3 ∧ Odd a)
  | .cn, a, b => b = 1 ∨ (b = 3 ∧ Even a)
  | .nc, a, b => b = 1 ∨ (b = 3 ∧ Even a)
  | .cd, a, b => b = 1 ∨ (b = 3 ∧ Even a)
  | .dc, a, b => b = 1 ∨ (b = 3 ∧ Even a)
  | .dn, _, b => b = 1 ∨ b = 2 ∨ b = 3
  | .nd, _, b => b = 1 ∨ b = 2 ∨ b = 3
  | .sc, _, b => b = 1 ∨ b = 2
  | .cs, _, b => b = 1 ∨ b = 2

noncomputable def realQuadField (d : ℝ) : Subfield ℝ :=
  Subfield.closure ({Real.sqrt d} : Set ℝ)

noncomputable def realBiquadField23 : Subfield ℝ :=
  Subfield.closure ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)

noncomputable def realTriquadField235 : Subfield ℝ :=
  Subfield.closure ({Real.sqrt 2, Real.sqrt 3, Real.sqrt 5} : Set ℝ)

noncomputable def JacobiFunc.minCoeffField : JacobiFunc → ℤ → ℕ → Subfield ℝ
  | .sn, a, b | .ns, a, b | .sd, a, b | .ds, a, b =>
      if b = 2 then realQuadField 2
      else if b = 3 then (if a % 2 = 0 then realQuadField 3 else ⊥)
      else if b = 5 then realQuadField 5
      else if b = 6 then realBiquadField23
      else ⊥
  | .cn, a, b | .nc, a, b | .cd, a, b | .dc, a, b =>
      if b = 2 then realQuadField 2
      else if b = 3 then (if a % 2 = 0 then ⊥ else realQuadField 3)
      else if b = 5 then realQuadField 5
      else if b = 6 then realBiquadField23
      else ⊥
  | .dn, _, b | .nd, _, b =>
      if b = 4 then realQuadField 2
      else if b = 5 then realQuadField 5
      else if b = 6 then realQuadField 3
      else if b = 12 then realBiquadField23
      else ⊥
  | .sc, _, b | .cs, _, b =>
      if b = 3 then realQuadField 3
      else if b = 4 then realQuadField 2
      else if b = 6 then realQuadField 3
      else if b = 12 then realBiquadField23
      else ⊥

noncomputable def thetanullVec {m : ℕ} (d : Fin m → ℕ) (k : ℝ) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim
    (fun j => thetaNull00 (ellipticNome k ^ d j))
    (fun j => thetaNull01 (ellipticNome k ^ d j))

def IsThetanullRationalOverPos (F : Subfield ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) F),
    (∀ j : Fin m, 0 < d j) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval₂ F.subtype (thetanullVec d k) Q ≠ 0 ∧
      f k = MvPolynomial.eval₂ F.subtype (thetanullVec d k) P /
        MvPolynomial.eval₂ F.subtype (thetanullVec d k) Q

def IsThetanullRationalOver (F : Subfield ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) F),
    (∀ j : Fin m, 0 < d j) ∧
    (∃ k₀ ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval₂ F.subtype (thetanullVec d k₀) Q ≠ 0) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval₂ F.subtype (thetanullVec d k) Q * f k =
        MvPolynomial.eval₂ F.subtype (thetanullVec d k) P

def IsThetanullRationalPos (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) ℝ),
    (∀ j : Fin m, 0 < d j) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval (thetanullVec d k) Q ≠ 0 ∧
      f k = MvPolynomial.eval (thetanullVec d k) P / MvPolynomial.eval (thetanullVec d k) Q

def IsThetanullRational (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) ℝ),
    (∀ j : Fin m, 0 < d j) ∧
    (∃ k₀ ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval (thetanullVec d k₀) Q ≠ 0) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval (thetanullVec d k) Q * f k = MvPolynomial.eval (thetanullVec d k) P

noncomputable def fracThetanullVec {m : ℕ} (s : Fin m → ℚ) (k : ℝ) :
    Fin m ⊕ Fin m ⊕ Fin m → ℂ :=
  Sum.elim
    (fun j => ((thetaNull00 (ellipticNome k ^ (s j : ℝ)) : ℝ) : ℂ))
    (Sum.elim
      (fun j => ((thetaNull01 (ellipticNome k ^ (s j : ℝ)) : ℝ) : ℂ))
      (fun j => ((thetaNull10 (ellipticNome k ^ (s j : ℝ)) : ℝ) : ℂ)))

def IsComplexFractionalThetanullRational (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (s : Fin m → ℚ) (P Q : MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) ℂ),
    (∀ j : Fin m, 0 < s j) ∧
    (∃ k₀ ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval (fracThetanullVec s k₀) Q ≠ 0) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval (fracThetanullVec s k) Q * ((f k : ℝ) : ℂ) =
        MvPolynomial.eval (fracThetanullVec s k) P

theorem level_three_and_five_thetanull_identities {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let q := ellipticNome k
    let K := ellipticK k
    0 < 3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2 ∧
      0 < 3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2 ∧
      0 < 5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1 ∧
      jacobiSn (K / 3) k =
        2 * thetaNull00 q ^ 2 / (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiSn (K / 3) k = (3 * thetaNull01 (q ^ 3) ^ 2 - thetaNull01 q ^ 2) /
        (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiCn (2 * K / 3) k = (3 * thetaNull00 (q ^ 3) ^ 2 - thetaNull00 q ^ 2) /
        (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiCn (2 * K / 3) k =
        2 * thetaNull01 q ^ 2 / (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiSn (K / 5) k = (Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q - 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiSn (3 * K / 5) k = (Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q + 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiCn (2 * K / 5) k = (Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q + 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiCn (4 * K / 5) k = (Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q - 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) := by
  sorry

theorem companion_division_value_identities {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let q := ellipticNome k
    let K := ellipticK k
    let kp := Real.sqrt (1 - k ^ 2)
    let α := thetaNull00 q - thetaNull01 q -
      Real.sqrt 2 * (thetaNull00 (q ^ 2) - thetaNull01 (q ^ 2))
    let β := thetaNull00 q - thetaNull01 q +
      Real.sqrt 2 * (thetaNull00 (q ^ 2) - thetaNull01 (q ^ 2))
    let x := Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q
    let y := Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q
    jacobiSn (K / 2) k = thetaNull00 q / (Real.sqrt 2 * thetaNull00 (q ^ 2)) ∧
      jacobiCn (K / 2) k = thetaNull01 q / (Real.sqrt 2 * thetaNull00 (q ^ 2)) ∧
      jacobiDn (K / 2) k = thetaNull01 q / thetaNull00 q ∧
      jacobiSc (K / 2) k = thetaNull00 q / thetaNull01 q ∧
      jacobiCn (K / 3) k = 2 * Real.sqrt 3 * thetaNull01 q * thetaNull01 (q ^ 3) /
        (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiSn (2 * K / 3) k = 2 * Real.sqrt 3 * thetaNull00 q * thetaNull00 (q ^ 3) /
        (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiDn (K / 3) k =
        thetaNull01 q * thetaNull01 (q ^ 3) / (thetaNull01 (q ^ 2) * thetaNull01 (q ^ 6)) ∧
      jacobiDn (2 * K / 3) k =
        thetaNull01 q ^ 3 * thetaNull01 (q ^ 6) / (thetaNull01 (q ^ 2) ^ 3 * thetaNull01 (q ^ 3)) ∧
      0 < α ∧ 0 < β ∧
      jacobiDn (K / 4) k = thetaNull01 q * β / (thetaNull00 q * α) ∧
      jacobiDn (3 * K / 4) k = thetaNull01 q * α / (thetaNull00 q * β) ∧
      jacobiSc (K / 4) k =
        (Real.sqrt 2 * thetaNull00 (q ^ 2) - thetaNull01 q) * α / (thetaNull01 q * β) ∧
      jacobiSc (3 * K / 4) k =
        (Real.sqrt 2 * thetaNull00 (q ^ 2) + thetaNull01 q) * β / (thetaNull01 q * α) ∧
      1 < x ∧ 1 < y ∧
      jacobiDn (K / 5) k = kp * (x - 1) / (y - 1) ∧
      jacobiDn (2 * K / 5) k = (y + 1) / (x + 1) ∧
      jacobiDn (3 * K / 5) k = kp * (x + 1) / (y + 1) ∧
      jacobiDn (4 * K / 5) k = (y - 1) / (x - 1) := by
  sorry

theorem thetanull_rational_jacobi_iff (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    let f := fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k
    (IsThetanullRationalOverPos realTriquadField235 f ↔ g.IsAdmissible a b) ∧
      (IsThetanullRationalPos f ↔ g.IsAdmissible a b) ∧
      (IsThetanullRational f ↔ g.IsAdmissible a b) ∧
      (IsComplexFractionalThetanullRational f ↔ g.IsAdmissible a b) := by
  sorry

theorem thetanull_rational_sn_iff (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : Int.gcd a b = 1) :
    (IsThetanullRational (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleSn a b) ∧
    (IsComplexFractionalThetanullRational
        (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleSn a b) := by
  sorry

theorem thetanull_rational_cn_iff (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : Int.gcd a b = 1) :
    (IsThetanullRational (fun k => jacobiCn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleCn a b) ∧
    (IsComplexFractionalThetanullRational
        (fun k => jacobiCn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleCn a b) := by
  sorry

theorem thetanull_rational_dn_iff (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : Int.gcd a b = 1) :
    (IsThetanullRational (fun k => jacobiDn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleDn b) ∧
    (IsComplexFractionalThetanullRational
        (fun k => jacobiDn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleDn b) := by
  sorry

theorem thetanull_rational_sc_iff (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : Int.gcd a b = 1)
    (hpole : ¬ (b = 1 ∧ Odd a)) :
    (IsThetanullRational (fun k => jacobiSc ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleSc b) ∧
    (IsComplexFractionalThetanullRational
        (fun k => jacobiSc ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleSc b) := by
  sorry

theorem not_thetanull_rational_prime_ge_seven (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hbp : b.Prime) (hb7 : 7 ≤ b) (hcop : Int.gcd a b = 1) :
    ¬ IsComplexFractionalThetanullRational
        (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k) ∧
      ¬ IsThetanullRational (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k) := by
  sorry

theorem not_thetanull_rational_all_odd_primes :
    ¬ (∀ (a : ℤ) (b : ℕ), b.Prime → Odd b → Int.gcd a b = 1 →
      IsThetanullRational (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k)) := by
  sorry

theorem not_thetanull_rational_all_rationals :
    ¬ (∀ (a : ℤ) (b : ℕ), 0 < b → Int.gcd a b = 1 →
      IsComplexFractionalThetanullRational
        (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k)) ∧
    ¬ (∀ (a : ℤ) (b : ℕ), 0 < b → Int.gcd a b = 1 →
      IsThetanullRational (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k)) := by
  sorry

theorem non_thetanull_rational_witnesses :
    ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 4) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 4) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (2 * ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (4 * ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (3 * ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSc (ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 7) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiDn (ellipticK k / 8) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 9) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 10) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 12) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiDn (ellipticK k / 15) k) := by
  sorry

theorem thetanull_rational_over_subfield_iff (F : Subfield ℝ) (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    let f := fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k
    (IsThetanullRationalOverPos F f ↔ g.IsAdmissible a b ∧ g.minCoeffField a b ≤ F) ∧
      (IsThetanullRationalOver F f ↔ g.IsAdmissible a b ∧ g.minCoeffField a b ≤ F) := by
  sorry

theorem min_coeff_fields_distinct :
    Real.sqrt 2 ∉ (⊥ : Subfield ℝ) ∧
      Real.sqrt 3 ∉ (⊥ : Subfield ℝ) ∧
      Real.sqrt 5 ∉ (⊥ : Subfield ℝ) ∧
      Real.sqrt 3 ∉ realQuadField 2 ∧
      Real.sqrt 2 ∉ realQuadField 3 ∧
      Real.sqrt 5 ∉ realBiquadField23 ∧
      (⊥ : Subfield ℝ) < realQuadField 2 ∧
      (⊥ : Subfield ℝ) < realQuadField 3 ∧
      (⊥ : Subfield ℝ) < realQuadField 5 ∧
      realQuadField 2 < realBiquadField23 ∧
      realQuadField 3 < realBiquadField23 ∧
      realBiquadField23 < realTriquadField235 ∧
      realQuadField 2 ≠ realQuadField 3 ∧
      realQuadField 2 ≠ realQuadField 5 ∧
      realQuadField 3 ≠ realQuadField 5 := by
  sorry

theorem thetanull_rational_over_rat_iff (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    let f := fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k
    (IsThetanullRationalOverPos ⊥ f ↔ g.IsRatAdmissible a b) ∧
      (IsThetanullRationalOver ⊥ f ↔ g.IsRatAdmissible a b) := by
  sorry

theorem level_three_and_five_parity_dichotomy :
    IsThetanullRationalOverPos ⊥ (fun k => jacobiSn (ellipticK k / 3) k) ∧
      IsThetanullRationalOverPos ⊥ (fun k => jacobiCn (2 * ellipticK k / 3) k) ∧
      ¬ IsThetanullRationalOver ⊥ (fun k => jacobiCn (ellipticK k / 3) k) ∧
      ¬ IsThetanullRationalOver ⊥ (fun k => jacobiSn (2 * ellipticK k / 3) k) ∧
      IsThetanullRationalOverPos (realQuadField 3) (fun k => jacobiCn (ellipticK k / 3) k) ∧
      IsThetanullRationalOverPos (realQuadField 3) (fun k => jacobiSn (2 * ellipticK k / 3) k) ∧
      IsThetanullRationalOverPos (realQuadField 5) (fun k => jacobiSn (ellipticK k / 5) k) ∧
      IsThetanullRationalOverPos (realQuadField 5) (fun k => jacobiSn (3 * ellipticK k / 5) k) ∧
      IsThetanullRationalOverPos (realQuadField 5) (fun k => jacobiCn (2 * ellipticK k / 5) k) ∧
      IsThetanullRationalOverPos (realQuadField 5) (fun k => jacobiCn (4 * ellipticK k / 5) k) ∧
      ¬ IsThetanullRationalOver ⊥ (fun k => jacobiSn (ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (2 * ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 5) k) := by
  sorry

theorem thetanull_rational_pow_iff (g : JacobiFunc) (a : ℤ) (b n : ℕ)
    (hb : 0 < b) (hn : 0 < n) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    let fn := fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k ^ n
    let cond := (Odd n ∧ g.IsAdmissible a b) ∨ (Even n ∧ IsAdmissibleDn b)
    (IsThetanullRationalOverPos realTriquadField235 fn ↔ cond) ∧
      (IsThetanullRationalPos fn ↔ cond) ∧
      (IsThetanullRational fn ↔ cond) ∧
      (IsComplexFractionalThetanullRational fn ↔ cond) := by
  sorry

theorem quadratic_thetanull_division_values :
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiSn (ellipticK k / 4) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 4) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiCn (ellipticK k / 4) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 4) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiSn (2 * ellipticK k / 5) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (2 * ellipticK k / 5) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiCn (ellipticK k / 5) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 5) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiSc (ellipticK k / 5) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSc (ellipticK k / 5) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiSn (ellipticK k / 12) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 12) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiCn (ellipticK k / 12) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 12) k)) := by
  sorry

theorem division_value_algebraic_over_int_thetanulls (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    ∃ P : Polynomial (MvPolynomial (Fin 2) ℤ),
      (∀ k ∈ Set.Ioo (0 : ℝ) 1,
        Polynomial.map (MvPolynomial.eval₂Hom (algebraMap ℤ ℝ)
          ![thetaNull00 (ellipticNome k), thetaNull01 (ellipticNome k)]) P ≠ 0) ∧
      (∀ k ∈ Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval (g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k)
          (Polynomial.map (MvPolynomial.eval₂Hom (algebraMap ℤ ℝ)
            ![thetaNull00 (ellipticNome k), thetaNull01 (ellipticNome k)]) P) = 0) := by
  sorry

end Mathoverflow459259

end
