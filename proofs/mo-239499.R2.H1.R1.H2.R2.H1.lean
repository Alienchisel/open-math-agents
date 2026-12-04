import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LucasPrimality

namespace Range1.Ordinary

private abbrev PrimeFactor := {p : ℕ // p.Prime}

private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

private theorem prime_mem_factors {p : ℕ} (hp : p.Prime) (factors : List PrimeFactor)
    (hd : p ∣ (factorValues factors).prod) : p ∈ factorValues factors := by
  induction factors with
  | nil => simp [factorValues, hp.ne_one] at hd
  | cons head tail ih =>
    change p ∣ head.val * (factorValues tail).prod at hd
    change p ∈ head.val :: factorValues tail
    rcases hp.dvd_mul.mp hd with first | rest
    · exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime_two_le head.property hp.two_le).1 first))
    · exact List.mem_cons.mpr (Or.inr (ih rest))

private theorem binaryPower_eq {m : ℕ} (z : ZMod m) (e : ℕ) : npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem primeOfLucas (m base : ℕ) (factors : List PrimeFactor)
    (complete : (factorValues factors).prod = m - 1)
    (fermat : npowBinRec (m - 1) (base : ZMod m) = 1)
    (order : ∀ p ∈ factorValues factors,
      npowBinRec ((m - 1) / p) (base : ZMod m) ≠ 1) : m.Prime := by
  refine lucas_primality m (base : ZMod m) (by simpa only [binaryPower_eq] using fermat) ?_
  intro p hp hd
  rw [← complete] at hd
  simpa only [binaryPower_eq] using order p (prime_mem_factors hp factors hd)

private def candidatesPassSquareTest (k p q : ℕ) : Prop :=
  73 < p → p ≤ q → k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) → (p * q) % 8 = 5 →
    (p * q - 4).sqrt ^ 2 ≠ p * q - 4

private instance (k p q : ℕ) : Decidable (candidatesPassSquareTest k p q) := by
  unfold candidatesPassSquareTest
  infer_instance

private theorem excludeFromFactorList {k p q n : ℕ} (factors : List PrimeFactor)
    (complete : (factorValues factors).prod = 2 ^ k + 1)
    (checked : ∀ p ∈ factorValues factors, ∀ q ∈ factorValues factors,
      candidatesPassSquareTest k p q)
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2))
    (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 := by
  intro h
  rw [← complete] at hpk hqk
  have noSq := checked p (prime_mem_factors hp factors hpk)
    q (prime_mem_factors hq factors hqk) hpbig hpq hg hmod
  have square : p * q - 4 = n ^ 2 := by omega
  rw [square, Nat.sqrt_eq'] at noSq
  exact noSq rfl

private theorem prime2 : Nat.Prime 2 := by decide +kernel

private theorem prime3 : Nat.Prime 3 := by decide +kernel

private theorem prime5 : Nat.Prime 5 := by decide +kernel

private theorem prime7 : Nat.Prime 7 := by decide +kernel

private theorem prime11 : Nat.Prime 11 := by decide +kernel

private theorem prime13 : Nat.Prime 13 := by decide +kernel

private theorem prime17 : Nat.Prime 17 := by decide +kernel

private theorem prime19 : Nat.Prime 19 := by decide +kernel

private theorem prime23 : Nat.Prime 23 := by decide +kernel

private theorem prime29 : Nat.Prime 29 := by decide +kernel

private theorem prime31 : Nat.Prime 31 := by decide +kernel

private theorem prime37 : Nat.Prime 37 := by decide +kernel

private theorem prime41 : Nat.Prime 41 := by decide +kernel

private theorem prime43 : Nat.Prime 43 := by decide +kernel

private theorem prime47 : Nat.Prime 47 := by decide +kernel

private theorem prime53 : Nat.Prime 53 := by decide +kernel

private theorem prime59 : Nat.Prime 59 := by decide +kernel

private theorem prime61 : Nat.Prime 61 := by decide +kernel

private theorem prime67 : Nat.Prime 67 := by decide +kernel

private theorem prime71 : Nat.Prime 71 := by decide +kernel

private theorem prime73 : Nat.Prime 73 := by decide +kernel

private theorem prime79 : Nat.Prime 79 := by decide +kernel

private theorem prime83 : Nat.Prime 83 := by decide +kernel

private theorem prime89 : Nat.Prime 89 := by decide +kernel

private theorem prime97 : Nat.Prime 97 := by decide +kernel

private theorem prime101 : Nat.Prime 101 := by decide +kernel

private theorem prime103 : Nat.Prime 103 := by decide +kernel

private theorem prime107 : Nat.Prime 107 := by decide +kernel

private theorem prime109 : Nat.Prime 109 := by decide +kernel

private theorem prime113 : Nat.Prime 113 := by decide +kernel

private theorem prime127 : Nat.Prime 127 := by decide +kernel

private theorem prime131 : Nat.Prime 131 := by decide +kernel

private theorem prime137 : Nat.Prime 137 := by decide +kernel

private theorem prime139 : Nat.Prime 139 := by decide +kernel

private theorem prime149 : Nat.Prime 149 := by decide +kernel

private theorem prime151 : Nat.Prime 151 := by decide +kernel

private theorem prime157 : Nat.Prime 157 := by decide +kernel

private theorem prime163 : Nat.Prime 163 := by decide +kernel

private theorem prime167 : Nat.Prime 167 := by decide +kernel

private theorem prime173 : Nat.Prime 173 := by decide +kernel

private theorem prime179 : Nat.Prime 179 := by decide +kernel

private theorem prime181 : Nat.Prime 181 := by decide +kernel

private theorem prime191 : Nat.Prime 191 := by decide +kernel

private theorem prime193 : Nat.Prime 193 := by decide +kernel

private theorem prime197 : Nat.Prime 197 := by decide +kernel

private theorem prime199 : Nat.Prime 199 := by decide +kernel

private theorem prime211 : Nat.Prime 211 := by decide +kernel

private theorem prime223 : Nat.Prime 223 := by decide +kernel

private theorem prime227 : Nat.Prime 227 := by decide +kernel

private theorem prime229 : Nat.Prime 229 := by decide +kernel

private theorem prime233 : Nat.Prime 233 := by decide +kernel

private theorem prime239 : Nat.Prime 239 := by decide +kernel

private theorem prime241 : Nat.Prime 241 := by decide +kernel

private theorem prime251 : Nat.Prime 251 := by decide +kernel

private theorem prime257 : Nat.Prime 257 := by decide +kernel

private theorem prime263 : Nat.Prime 263 := by decide +kernel

private theorem prime269 : Nat.Prime 269 := by decide +kernel

private theorem prime271 : Nat.Prime 271 := by decide +kernel

private theorem prime277 : Nat.Prime 277 := by decide +kernel

private theorem prime281 : Nat.Prime 281 := by decide +kernel

private theorem prime283 : Nat.Prime 283 := by decide +kernel

private theorem prime293 : Nat.Prime 293 := by decide +kernel

private theorem prime307 : Nat.Prime 307 := by decide +kernel

private theorem prime311 : Nat.Prime 311 := by decide +kernel

private theorem prime313 : Nat.Prime 313 := by decide +kernel

private theorem prime317 : Nat.Prime 317 := by decide +kernel

private theorem prime331 : Nat.Prime 331 := by decide +kernel

private theorem prime337 : Nat.Prime 337 := by decide +kernel

private theorem prime347 : Nat.Prime 347 := by decide +kernel

private theorem prime349 : Nat.Prime 349 := by decide +kernel

private theorem prime353 : Nat.Prime 353 := by decide +kernel

private theorem prime359 : Nat.Prime 359 := by decide +kernel

private theorem prime367 : Nat.Prime 367 := by decide +kernel

private theorem prime373 : Nat.Prime 373 := by decide +kernel

private theorem prime379 : Nat.Prime 379 := by decide +kernel

private theorem prime389 : Nat.Prime 389 := by decide +kernel

private theorem prime397 : Nat.Prime 397 := by decide +kernel

private theorem prime401 : Nat.Prime 401 := by decide +kernel

private theorem prime409 : Nat.Prime 409 := by decide +kernel

private theorem prime419 : Nat.Prime 419 := by decide +kernel

private theorem prime421 : Nat.Prime 421 := by decide +kernel

private theorem prime431 : Nat.Prime 431 := by decide +kernel

private theorem prime439 : Nat.Prime 439 := by decide +kernel

private theorem prime443 : Nat.Prime 443 := by decide +kernel

private theorem prime449 : Nat.Prime 449 := by decide +kernel

private theorem prime457 : Nat.Prime 457 := by decide +kernel

private theorem prime461 : Nat.Prime 461 := by decide +kernel

private theorem prime463 : Nat.Prime 463 := by decide +kernel

private theorem prime467 : Nat.Prime 467 := by decide +kernel

private theorem prime479 : Nat.Prime 479 := by decide +kernel

private theorem prime491 : Nat.Prime 491 := by decide +kernel

private theorem prime499 : Nat.Prime 499 := by decide +kernel

private theorem prime503 : Nat.Prime 503 := by decide +kernel

private theorem prime509 : Nat.Prime 509 := by decide +kernel

private theorem prime521 : Nat.Prime 521 := by decide +kernel

private theorem prime547 : Nat.Prime 547 := by decide +kernel

private theorem prime557 : Nat.Prime 557 := by decide +kernel

private theorem prime563 : Nat.Prime 563 := by decide +kernel

private theorem prime577 : Nat.Prime 577 := by decide +kernel

private theorem prime593 : Nat.Prime 593 := by decide +kernel

private theorem prime601 : Nat.Prime 601 := by decide +kernel

private theorem prime607 : Nat.Prime 607 := by decide +kernel

private theorem prime617 : Nat.Prime 617 := by decide +kernel

private theorem prime631 : Nat.Prime 631 := by decide +kernel

private theorem prime643 : Nat.Prime 643 := by decide +kernel

private theorem prime647 : Nat.Prime 647 := by decide +kernel

private theorem prime653 : Nat.Prime 653 := by decide +kernel

private theorem prime659 : Nat.Prime 659 := by decide +kernel

private theorem prime677 : Nat.Prime 677 := by decide +kernel

private theorem prime683 : Nat.Prime 683 := by decide +kernel

private theorem prime691 : Nat.Prime 691 := by decide +kernel

private theorem prime709 : Nat.Prime 709 := by decide +kernel

private theorem prime719 : Nat.Prime 719 := by decide +kernel

private theorem prime727 : Nat.Prime 727 := by decide +kernel

private theorem prime733 : Nat.Prime 733 := by decide +kernel

private theorem prime739 : Nat.Prime 739 := by decide +kernel

private theorem prime743 : Nat.Prime 743 := by decide +kernel

private theorem prime757 : Nat.Prime 757 := by decide +kernel

private theorem prime769 : Nat.Prime 769 := by decide +kernel

private theorem prime773 : Nat.Prime 773 := by decide +kernel

private theorem prime797 : Nat.Prime 797 := by decide +kernel

private theorem prime809 : Nat.Prime 809 := by decide +kernel

private theorem prime821 : Nat.Prime 821 := by decide +kernel

private theorem prime829 : Nat.Prime 829 := by decide +kernel

private theorem prime853 : Nat.Prime 853 := by decide +kernel

private theorem prime863 : Nat.Prime 863 := by decide +kernel

private theorem prime877 : Nat.Prime 877 := by decide +kernel

private theorem prime881 : Nat.Prime 881 := by decide +kernel

private theorem prime907 : Nat.Prime 907 := by decide +kernel

private theorem prime911 : Nat.Prime 911 := by decide +kernel

private theorem prime919 : Nat.Prime 919 := by decide +kernel

private theorem prime929 : Nat.Prime 929 := by decide +kernel

private theorem prime937 : Nat.Prime 937 := by decide +kernel

private theorem prime947 : Nat.Prime 947 := by decide +kernel

private theorem prime971 : Nat.Prime 971 := by decide +kernel

private theorem prime983 : Nat.Prime 983 := by decide +kernel

private theorem prime1019 : Nat.Prime 1019 :=
  primeOfLucas 1019 2
    [⟨2, prime2⟩, ⟨509, prime509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1031 : Nat.Prime 1031 :=
  primeOfLucas 1031 14
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1033 : Nat.Prime 1033 :=
  primeOfLucas 1033 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1049 : Nat.Prime 1049 :=
  primeOfLucas 1049 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1087 : Nat.Prime 1087 :=
  primeOfLucas 1087 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1091 : Nat.Prime 1091 :=
  primeOfLucas 1091 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1093 : Nat.Prime 1093 :=
  primeOfLucas 1093 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1097 : Nat.Prime 1097 :=
  primeOfLucas 1097 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1103 : Nat.Prime 1103 :=
  primeOfLucas 1103 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1109 : Nat.Prime 1109 :=
  primeOfLucas 1109 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1153 : Nat.Prime 1153 :=
  primeOfLucas 1153 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1163 : Nat.Prime 1163 :=
  primeOfLucas 1163 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1171 : Nat.Prime 1171 :=
  primeOfLucas 1171 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1181 : Nat.Prime 1181 :=
  primeOfLucas 1181 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1213 : Nat.Prime 1213 :=
  primeOfLucas 1213 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1223 : Nat.Prime 1223 :=
  primeOfLucas 1223 5
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1249 : Nat.Prime 1249 :=
  primeOfLucas 1249 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1297 : Nat.Prime 1297 :=
  primeOfLucas 1297 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1321 : Nat.Prime 1321 :=
  primeOfLucas 1321 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1327 : Nat.Prime 1327 :=
  primeOfLucas 1327 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1361 : Nat.Prime 1361 :=
  primeOfLucas 1361 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1367 : Nat.Prime 1367 :=
  primeOfLucas 1367 5
    [⟨2, prime2⟩, ⟨683, prime683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1381 : Nat.Prime 1381 :=
  primeOfLucas 1381 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1409 : Nat.Prime 1409 :=
  primeOfLucas 1409 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1423 : Nat.Prime 1423 :=
  primeOfLucas 1423 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1429 : Nat.Prime 1429 :=
  primeOfLucas 1429 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1447 : Nat.Prime 1447 :=
  primeOfLucas 1447 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1459 : Nat.Prime 1459 :=
  primeOfLucas 1459 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1481 : Nat.Prime 1481 :=
  primeOfLucas 1481 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1483 : Nat.Prime 1483 :=
  primeOfLucas 1483 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1487 : Nat.Prime 1487 :=
  primeOfLucas 1487 5
    [⟨2, prime2⟩, ⟨743, prime743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1499 : Nat.Prime 1499 :=
  primeOfLucas 1499 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1531 : Nat.Prime 1531 :=
  primeOfLucas 1531 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1543 : Nat.Prime 1543 :=
  primeOfLucas 1543 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1567 : Nat.Prime 1567 :=
  primeOfLucas 1567 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1579 : Nat.Prime 1579 :=
  primeOfLucas 1579 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨263, prime263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1597 : Nat.Prime 1597 :=
  primeOfLucas 1597 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1613 : Nat.Prime 1613 :=
  primeOfLucas 1613 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1667 : Nat.Prime 1667 :=
  primeOfLucas 1667 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1693 : Nat.Prime 1693 :=
  primeOfLucas 1693 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1709 : Nat.Prime 1709 :=
  primeOfLucas 1709 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1741 : Nat.Prime 1741 :=
  primeOfLucas 1741 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1801 : Nat.Prime 1801 :=
  primeOfLucas 1801 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1823 : Nat.Prime 1823 :=
  primeOfLucas 1823 5
    [⟨2, prime2⟩, ⟨911, prime911⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1831 : Nat.Prime 1831 :=
  primeOfLucas 1831 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1889 : Nat.Prime 1889 :=
  primeOfLucas 1889 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1931 : Nat.Prime 1931 :=
  primeOfLucas 1931 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1951 : Nat.Prime 1951 :=
  primeOfLucas 1951 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1973 : Nat.Prime 1973 :=
  primeOfLucas 1973 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1979 : Nat.Prime 1979 :=
  primeOfLucas 1979 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1993 : Nat.Prime 1993 :=
  primeOfLucas 1993 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2039 : Nat.Prime 2039 :=
  primeOfLucas 2039 7
    [⟨2, prime2⟩, ⟨1019, prime1019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2063 : Nat.Prime 2063 :=
  primeOfLucas 2063 5
    [⟨2, prime2⟩, ⟨1031, prime1031⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2089 : Nat.Prime 2089 :=
  primeOfLucas 2089 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2113 : Nat.Prime 2113 :=
  primeOfLucas 2113 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2129 : Nat.Prime 2129 :=
  primeOfLucas 2129 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2153 : Nat.Prime 2153 :=
  primeOfLucas 2153 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2239 : Nat.Prime 2239 :=
  primeOfLucas 2239 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨373, prime373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2309 : Nat.Prime 2309 :=
  primeOfLucas 2309 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨577, prime577⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2311 : Nat.Prime 2311 :=
  primeOfLucas 2311 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2333 : Nat.Prime 2333 :=
  primeOfLucas 2333 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2371 : Nat.Prime 2371 :=
  primeOfLucas 2371 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2393 : Nat.Prime 2393 :=
  primeOfLucas 2393 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2423 : Nat.Prime 2423 :=
  primeOfLucas 2423 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2447 : Nat.Prime 2447 :=
  primeOfLucas 2447 5
    [⟨2, prime2⟩, ⟨1223, prime1223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2503 : Nat.Prime 2503 :=
  primeOfLucas 2503 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2539 : Nat.Prime 2539 :=
  primeOfLucas 2539 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2557 : Nat.Prime 2557 :=
  primeOfLucas 2557 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2609 : Nat.Prime 2609 :=
  primeOfLucas 2609 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2621 : Nat.Prime 2621 :=
  primeOfLucas 2621 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2671 : Nat.Prime 2671 :=
  primeOfLucas 2671 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2677 : Nat.Prime 2677 :=
  primeOfLucas 2677 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2683 : Nat.Prime 2683 :=
  primeOfLucas 2683 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2699 : Nat.Prime 2699 :=
  primeOfLucas 2699 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2713 : Nat.Prime 2713 :=
  primeOfLucas 2713 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2729 : Nat.Prime 2729 :=
  primeOfLucas 2729 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2731 : Nat.Prime 2731 :=
  primeOfLucas 2731 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2741 : Nat.Prime 2741 :=
  primeOfLucas 2741 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2749 : Nat.Prime 2749 :=
  primeOfLucas 2749 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨229, prime229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2753 : Nat.Prime 2753 :=
  primeOfLucas 2753 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2801 : Nat.Prime 2801 :=
  primeOfLucas 2801 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2833 : Nat.Prime 2833 :=
  primeOfLucas 2833 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2851 : Nat.Prime 2851 :=
  primeOfLucas 2851 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2857 : Nat.Prime 2857 :=
  primeOfLucas 2857 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2953 : Nat.Prime 2953 :=
  primeOfLucas 2953 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2963 : Nat.Prime 2963 :=
  primeOfLucas 2963 2
    [⟨2, prime2⟩, ⟨1481, prime1481⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3001 : Nat.Prime 3001 :=
  primeOfLucas 3001 14
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3019 : Nat.Prime 3019 :=
  primeOfLucas 3019 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨503, prime503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3089 : Nat.Prime 3089 :=
  primeOfLucas 3089 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3109 : Nat.Prime 3109 :=
  primeOfLucas 3109 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3121 : Nat.Prime 3121 :=
  primeOfLucas 3121 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3191 : Nat.Prime 3191 :=
  primeOfLucas 3191 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3217 : Nat.Prime 3217 :=
  primeOfLucas 3217 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3221 : Nat.Prime 3221 :=
  primeOfLucas 3221 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3229 : Nat.Prime 3229 :=
  primeOfLucas 3229 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3307 : Nat.Prime 3307 :=
  primeOfLucas 3307 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3461 : Nat.Prime 3461 :=
  primeOfLucas 3461 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3491 : Nat.Prime 3491 :=
  primeOfLucas 3491 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3607 : Nat.Prime 3607 :=
  primeOfLucas 3607 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨601, prime601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3617 : Nat.Prime 3617 :=
  primeOfLucas 3617 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3631 : Nat.Prime 3631 :=
  primeOfLucas 3631 15
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3691 : Nat.Prime 3691 :=
  primeOfLucas 3691 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3727 : Nat.Prime 3727 :=
  primeOfLucas 3727 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3761 : Nat.Prime 3761 :=
  primeOfLucas 3761 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3767 : Nat.Prime 3767 :=
  primeOfLucas 3767 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3779 : Nat.Prime 3779 :=
  primeOfLucas 3779 2
    [⟨2, prime2⟩, ⟨1889, prime1889⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3797 : Nat.Prime 3797 :=
  primeOfLucas 3797 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3833 : Nat.Prime 3833 :=
  primeOfLucas 3833 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨479, prime479⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3851 : Nat.Prime 3851 :=
  primeOfLucas 3851 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3881 : Nat.Prime 3881 :=
  primeOfLucas 3881 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3929 : Nat.Prime 3929 :=
  primeOfLucas 3929 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨491, prime491⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3947 : Nat.Prime 3947 :=
  primeOfLucas 3947 2
    [⟨2, prime2⟩, ⟨1973, prime1973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4027 : Nat.Prime 4027 :=
  primeOfLucas 4027 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4079 : Nat.Prime 4079 :=
  primeOfLucas 4079 11
    [⟨2, prime2⟩, ⟨2039, prime2039⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4127 : Nat.Prime 4127 :=
  primeOfLucas 4127 5
    [⟨2, prime2⟩, ⟨2063, prime2063⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4463 : Nat.Prime 4463 :=
  primeOfLucas 4463 5
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4481 : Nat.Prime 4481 :=
  primeOfLucas 4481 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4591 : Nat.Prime 4591 :=
  primeOfLucas 4591 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4603 : Nat.Prime 4603 :=
  primeOfLucas 4603 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4657 : Nat.Prime 4657 :=
  primeOfLucas 4657 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4729 : Nat.Prime 4729 :=
  primeOfLucas 4729 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4733 : Nat.Prime 4733 :=
  primeOfLucas 4733 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4909 : Nat.Prime 4909 :=
  primeOfLucas 4909 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4937 : Nat.Prime 4937 :=
  primeOfLucas 4937 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨617, prime617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4987 : Nat.Prime 4987 :=
  primeOfLucas 4987 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5051 : Nat.Prime 5051 :=
  primeOfLucas 5051 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5119 : Nat.Prime 5119 :=
  primeOfLucas 5119 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨853, prime853⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5189 : Nat.Prime 5189 :=
  primeOfLucas 5189 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1297, prime1297⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5233 : Nat.Prime 5233 :=
  primeOfLucas 5233 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5297 : Nat.Prime 5297 :=
  primeOfLucas 5297 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5303 : Nat.Prime 5303 :=
  primeOfLucas 5303 5
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5399 : Nat.Prime 5399 :=
  primeOfLucas 5399 7
    [⟨2, prime2⟩, ⟨2699, prime2699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5419 : Nat.Prime 5419 :=
  primeOfLucas 5419 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5443 : Nat.Prime 5443 :=
  primeOfLucas 5443 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨907, prime907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5503 : Nat.Prime 5503 :=
  primeOfLucas 5503 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5557 : Nat.Prime 5557 :=
  primeOfLucas 5557 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨463, prime463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5569 : Nat.Prime 5569 :=
  primeOfLucas 5569 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5581 : Nat.Prime 5581 :=
  primeOfLucas 5581 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5623 : Nat.Prime 5623 :=
  primeOfLucas 5623 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨937, prime937⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5659 : Nat.Prime 5659 :=
  primeOfLucas 5659 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5669 : Nat.Prime 5669 :=
  primeOfLucas 5669 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5701 : Nat.Prime 5701 :=
  primeOfLucas 5701 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5821 : Nat.Prime 5821 :=
  primeOfLucas 5821 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5927 : Nat.Prime 5927 :=
  primeOfLucas 5927 5
    [⟨2, prime2⟩, ⟨2963, prime2963⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5987 : Nat.Prime 5987 :=
  primeOfLucas 5987 2
    [⟨2, prime2⟩, ⟨41, prime41⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6199 : Nat.Prime 6199 :=
  primeOfLucas 6199 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1033, prime1033⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6217 : Nat.Prime 6217 :=
  primeOfLucas 6217 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6421 : Nat.Prime 6421 :=
  primeOfLucas 6421 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6947 : Nat.Prime 6947 :=
  primeOfLucas 6947 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7321 : Nat.Prime 7321 :=
  primeOfLucas 7321 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7433 : Nat.Prime 7433 :=
  primeOfLucas 7433 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨929, prime929⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7573 : Nat.Prime 7573 :=
  primeOfLucas 7573 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨631, prime631⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7703 : Nat.Prime 7703 :=
  primeOfLucas 7703 5
    [⟨2, prime2⟩, ⟨3851, prime3851⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8089 : Nat.Prime 8089 :=
  primeOfLucas 8089 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8191 : Nat.Prime 8191 :=
  primeOfLucas 8191 17
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8221 : Nat.Prime 8221 :=
  primeOfLucas 8221 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8293 : Nat.Prime 8293 :=
  primeOfLucas 8293 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨691, prime691⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8629 : Nat.Prime 8629 :=
  primeOfLucas 8629 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨719, prime719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8647 : Nat.Prime 8647 :=
  primeOfLucas 8647 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8681 : Nat.Prime 8681 :=
  primeOfLucas 8681 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9103 : Nat.Prime 9103 :=
  primeOfLucas 9103 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9227 : Nat.Prime 9227 :=
  primeOfLucas 9227 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨659, prime659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9413 : Nat.Prime 9413 :=
  primeOfLucas 9413 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9679 : Nat.Prime 9679 :=
  primeOfLucas 9679 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1613, prime1613⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9781 : Nat.Prime 9781 :=
  primeOfLucas 9781 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9929 : Nat.Prime 9929 :=
  primeOfLucas 9929 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10103 : Nat.Prime 10103 :=
  primeOfLucas 10103 5
    [⟨2, prime2⟩, ⟨5051, prime5051⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10289 : Nat.Prime 10289 :=
  primeOfLucas 10289 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨643, prime643⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10321 : Nat.Prime 10321 :=
  primeOfLucas 10321 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10453 : Nat.Prime 10453 :=
  primeOfLucas 10453 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10531 : Nat.Prime 10531 :=
  primeOfLucas 10531 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10607 : Nat.Prime 10607 :=
  primeOfLucas 10607 5
    [⟨2, prime2⟩, ⟨5303, prime5303⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10733 : Nat.Prime 10733 :=
  primeOfLucas 10733 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2683, prime2683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11261 : Nat.Prime 11261 :=
  primeOfLucas 11261 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨563, prime563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11329 : Nat.Prime 11329 :=
  primeOfLucas 11329 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11467 : Nat.Prime 11467 :=
  primeOfLucas 11467 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11597 : Nat.Prime 11597 :=
  primeOfLucas 11597 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12161 : Nat.Prime 12161 :=
  primeOfLucas 12161 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12503 : Nat.Prime 12503 :=
  primeOfLucas 12503 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12517 : Nat.Prime 12517 :=
  primeOfLucas 12517 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12697 : Nat.Prime 12697 :=
  primeOfLucas 12697 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12973 : Nat.Prime 12973 :=
  primeOfLucas 12973 14
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13331 : Nat.Prime 13331 :=
  primeOfLucas 13331 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨31, prime31⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14449 : Nat.Prime 14449 :=
  primeOfLucas 14449 22
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14831 : Nat.Prime 14831 :=
  primeOfLucas 14831 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1483, prime1483⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15073 : Nat.Prime 15073 :=
  primeOfLucas 15073 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨157, prime157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15137 : Nat.Prime 15137 :=
  primeOfLucas 15137 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15443 : Nat.Prime 15443 :=
  primeOfLucas 15443 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨1103, prime1103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15667 : Nat.Prime 15667 :=
  primeOfLucas 15667 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨373, prime373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15727 : Nat.Prime 15727 :=
  primeOfLucas 15727 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2621, prime2621⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15901 : Nat.Prime 15901 :=
  primeOfLucas 15901 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16301 : Nat.Prime 16301 :=
  primeOfLucas 16301 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16519 : Nat.Prime 16519 :=
  primeOfLucas 16519 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2753, prime2753⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16673 : Nat.Prime 16673 :=
  primeOfLucas 16673 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨521, prime521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16921 : Nat.Prime 16921 :=
  primeOfLucas 16921 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17029 : Nat.Prime 17029 :=
  primeOfLucas 17029 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17041 : Nat.Prime 17041 :=
  primeOfLucas 17041 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18061 : Nat.Prime 18061 :=
  primeOfLucas 18061 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18439 : Nat.Prime 18439 :=
  primeOfLucas 18439 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨439, prime439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18757 : Nat.Prime 18757 :=
  primeOfLucas 18757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨521, prime521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18797 : Nat.Prime 18797 :=
  primeOfLucas 18797 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19139 : Nat.Prime 19139 :=
  primeOfLucas 19139 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨1367, prime1367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19319 : Nat.Prime 19319 :=
  primeOfLucas 19319 11
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨743, prime743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19961 : Nat.Prime 19961 :=
  primeOfLucas 19961 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨499, prime499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20879 : Nat.Prime 20879 :=
  primeOfLucas 20879 11
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21757 : Nat.Prime 21757 :=
  primeOfLucas 21757 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21773 : Nat.Prime 21773 :=
  primeOfLucas 21773 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5443, prime5443⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21841 : Nat.Prime 21841 :=
  primeOfLucas 21841 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22111 : Nat.Prime 22111 :=
  primeOfLucas 22111 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22277 : Nat.Prime 22277 :=
  primeOfLucas 22277 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5569, prime5569⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22279 : Nat.Prime 22279 :=
  primeOfLucas 22279 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨47, prime47⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22907 : Nat.Prime 22907 :=
  primeOfLucas 22907 5
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨881, prime881⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime23669 : Nat.Prime 23669 :=
  primeOfLucas 23669 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨61, prime61⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime23689 : Nat.Prime 23689 :=
  primeOfLucas 23689 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime24473 : Nat.Prime 24473 :=
  primeOfLucas 24473 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25391 : Nat.Prime 25391 :=
  primeOfLucas 25391 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2539, prime2539⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25601 : Nat.Prime 25601 :=
  primeOfLucas 25601 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26177 : Nat.Prime 26177 :=
  primeOfLucas 26177 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26417 : Nat.Prime 26417 :=
  primeOfLucas 26417 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26947 : Nat.Prime 26947 :=
  primeOfLucas 26947 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨499, prime499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27647 : Nat.Prime 27647 :=
  primeOfLucas 27647 5
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨601, prime601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27733 : Nat.Prime 27733 :=
  primeOfLucas 27733 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2311, prime2311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30137 : Nat.Prime 30137 :=
  primeOfLucas 30137 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3767, prime3767⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30553 : Nat.Prime 30553 :=
  primeOfLucas 30553 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30707 : Nat.Prime 30707 :=
  primeOfLucas 30707 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1181, prime1181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30841 : Nat.Prime 30841 :=
  primeOfLucas 30841 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31249 : Nat.Prime 31249 :=
  primeOfLucas 31249 23
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31393 : Nat.Prime 31393 :=
  primeOfLucas 31393 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime32603 : Nat.Prime 32603 :=
  primeOfLucas 32603 2
    [⟨2, prime2⟩, ⟨16301, prime16301⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33347 : Nat.Prime 33347 :=
  primeOfLucas 33347 2
    [⟨2, prime2⟩, ⟨16673, prime16673⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33521 : Nat.Prime 33521 :=
  primeOfLucas 33521 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨419, prime419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33613 : Nat.Prime 33613 :=
  primeOfLucas 33613 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2801, prime2801⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33713 : Nat.Prime 33713 :=
  primeOfLucas 33713 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33997 : Nat.Prime 33997 :=
  primeOfLucas 33997 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2833, prime2833⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime34283 : Nat.Prime 34283 :=
  primeOfLucas 34283 2
    [⟨2, prime2⟩, ⟨61, prime61⟩, ⟨281, prime281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime34913 : Nat.Prime 34913 :=
  primeOfLucas 34913 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1091, prime1091⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36161 : Nat.Prime 36161 :=
  primeOfLucas 36161 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime37423 : Nat.Prime 37423 :=
  primeOfLucas 37423 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime37447 : Nat.Prime 37447 :=
  primeOfLucas 37447 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨79, prime79⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime37717 : Nat.Prime 37717 :=
  primeOfLucas 37717 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨449, prime449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38543 : Nat.Prime 38543 :=
  primeOfLucas 38543 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨2753, prime2753⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38639 : Nat.Prime 38639 :=
  primeOfLucas 38639 29
    [⟨2, prime2⟩, ⟨19319, prime19319⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38767 : Nat.Prime 38767 :=
  primeOfLucas 38767 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38959 : Nat.Prime 38959 :=
  primeOfLucas 38959 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime39367 : Nat.Prime 39367 :=
  primeOfLucas 39367 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime39631 : Nat.Prime 39631 :=
  primeOfLucas 39631 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨1321, prime1321⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime39937 : Nat.Prime 39937 :=
  primeOfLucas 39937 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime41201 : Nat.Prime 41201 :=
  primeOfLucas 41201 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime45317 : Nat.Prime 45317 :=
  primeOfLucas 45317 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11329, prime11329⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime45869 : Nat.Prime 45869 :=
  primeOfLucas 45869 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11467, prime11467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime46027 : Nat.Prime 46027 :=
  primeOfLucas 46027 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨2557, prime2557⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime46957 : Nat.Prime 46957 :=
  primeOfLucas 46957 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47189 : Nat.Prime 47189 :=
  primeOfLucas 47189 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨47, prime47⟩, ⟨251, prime251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47581 : Nat.Prime 47581 :=
  primeOfLucas 47581 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47681 : Nat.Prime 47681 :=
  primeOfLucas 47681 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime49477 : Nat.Prime 49477 :=
  primeOfLucas 49477 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50207 : Nat.Prime 50207 :=
  primeOfLucas 50207 5
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1931, prime1931⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50789 : Nat.Prime 50789 :=
  primeOfLucas 50789 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨12697, prime12697⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50833 : Nat.Prime 50833 :=
  primeOfLucas 50833 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨353, prime353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50891 : Nat.Prime 50891 :=
  primeOfLucas 50891 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨727, prime727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime51521 : Nat.Prime 51521 :=
  primeOfLucas 51521 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime52543 : Nat.Prime 52543 :=
  primeOfLucas 52543 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime52757 : Nat.Prime 52757 :=
  primeOfLucas 52757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime52837 : Nat.Prime 52837 :=
  primeOfLucas 52837 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime54163 : Nat.Prime 54163 :=
  primeOfLucas 54163 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime55511 : Nat.Prime 55511 :=
  primeOfLucas 55511 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime59659 : Nat.Prime 59659 :=
  primeOfLucas 59659 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime59797 : Nat.Prime 59797 :=
  primeOfLucas 59797 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime60293 : Nat.Prime 60293 :=
  primeOfLucas 60293 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨15073, prime15073⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime61681 : Nat.Prime 61681 :=
  primeOfLucas 61681 29
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime61927 : Nat.Prime 61927 :=
  primeOfLucas 61927 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨10321, prime10321⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime62219 : Nat.Prime 62219 :=
  primeOfLucas 62219 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨2393, prime2393⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime65699 : Nat.Prime 65699 :=
  primeOfLucas 65699 2
    [⟨2, prime2⟩, ⟨107, prime107⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime65831 : Nat.Prime 65831 :=
  primeOfLucas 65831 31
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨227, prime227⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime67427 : Nat.Prime 67427 :=
  primeOfLucas 67427 2
    [⟨2, prime2⟩, ⟨33713, prime33713⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime67567 : Nat.Prime 67567 :=
  primeOfLucas 67567 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11261, prime11261⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime67763 : Nat.Prime 67763 :=
  primeOfLucas 67763 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨1993, prime1993⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime67979 : Nat.Prime 67979 :=
  primeOfLucas 67979 2
    [⟨2, prime2⟩, ⟨41, prime41⟩, ⟨829, prime829⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime68567 : Nat.Prime 68567 :=
  primeOfLucas 68567 5
    [⟨2, prime2⟩, ⟨34283, prime34283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime70639 : Nat.Prime 70639 :=
  primeOfLucas 70639 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime75731 : Nat.Prime 75731 :=
  primeOfLucas 75731 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7573, prime7573⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime77279 : Nat.Prime 77279 :=
  primeOfLucas 77279 11
    [⟨2, prime2⟩, ⟨38639, prime38639⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime78941 : Nat.Prime 78941 :=
  primeOfLucas 78941 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨3947, prime3947⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime83761 : Nat.Prime 83761 :=
  primeOfLucas 83761 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime86197 : Nat.Prime 86197 :=
  primeOfLucas 86197 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨653, prime653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime87211 : Nat.Prime 87211 :=
  primeOfLucas 87211 13
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime87221 : Nat.Prime 87221 :=
  primeOfLucas 87221 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime88873 : Nat.Prime 88873 :=
  primeOfLucas 88873 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime93463 : Nat.Prime 93463 :=
  primeOfLucas 93463 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨421, prime421⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime94379 : Nat.Prime 94379 :=
  primeOfLucas 94379 2
    [⟨2, prime2⟩, ⟨47189, prime47189⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime94547 : Nat.Prime 94547 :=
  primeOfLucas 94547 2
    [⟨2, prime2⟩, ⟨41, prime41⟩, ⟨1153, prime1153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime95089 : Nat.Prime 95089 :=
  primeOfLucas 95089 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨283, prime283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime97171 : Nat.Prime 97171 :=
  primeOfLucas 97171 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨41, prime41⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime97561 : Nat.Prime 97561 :=
  primeOfLucas 97561 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime98257 : Nat.Prime 98257 :=
  primeOfLucas 98257 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime99719 : Nat.Prime 99719 :=
  primeOfLucas 99719 7
    [⟨2, prime2⟩, ⟨73, prime73⟩, ⟨683, prime683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime100801 : Nat.Prime 100801 :=
  primeOfLucas 100801 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101501 : Nat.Prime 101501 :=
  primeOfLucas 101501 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101653 : Nat.Prime 101653 :=
  primeOfLucas 101653 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101863 : Nat.Prime 101863 :=
  primeOfLucas 101863 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5659, prime5659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime104729 : Nat.Prime 104729 :=
  primeOfLucas 104729 12
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime107843 : Nat.Prime 107843 :=
  primeOfLucas 107843 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7703, prime7703⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime108107 : Nat.Prime 108107 :=
  primeOfLucas 108107 2
    [⟨2, prime2⟩, ⟨191, prime191⟩, ⟨283, prime283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime109097 : Nat.Prime 109097 :=
  primeOfLucas 109097 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1049, prime1049⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime109717 : Nat.Prime 109717 :=
  primeOfLucas 109717 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨41, prime41⟩, ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime117101 : Nat.Prime 117101 :=
  primeOfLucas 117101 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨1171, prime1171⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime121369 : Nat.Prime 121369 :=
  primeOfLucas 121369 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨389, prime389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime126151 : Nat.Prime 126151 :=
  primeOfLucas 126151 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime127681 : Nat.Prime 127681 :=
  primeOfLucas 127681 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime131101 : Nat.Prime 131101 :=
  primeOfLucas 131101 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime132661 : Nat.Prime 132661 :=
  primeOfLucas 132661 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime133379 : Nat.Prime 133379 :=
  primeOfLucas 133379 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨1361, prime1361⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime135059 : Nat.Prime 135059 :=
  primeOfLucas 135059 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨877, prime877⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime135433 : Nat.Prime 135433 :=
  primeOfLucas 135433 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime137723 : Nat.Prime 137723 :=
  primeOfLucas 137723 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨5297, prime5297⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime142553 : Nat.Prime 142553 :=
  primeOfLucas 142553 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime144709 : Nat.Prime 144709 :=
  primeOfLucas 144709 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨389, prime389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime148471 : Nat.Prime 148471 :=
  primeOfLucas 148471 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime148997 : Nat.Prime 148997 :=
  primeOfLucas 148997 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨193, prime193⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime151681 : Nat.Prime 151681 :=
  primeOfLucas 151681 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime159629 : Nat.Prime 159629 :=
  primeOfLucas 159629 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨5701, prime5701⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime160969 : Nat.Prime 160969 :=
  primeOfLucas 160969 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨353, prime353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime162751 : Nat.Prime 162751 :=
  primeOfLucas 162751 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime162917 : Nat.Prime 162917 :=
  primeOfLucas 162917 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime165709 : Nat.Prime 165709 :=
  primeOfLucas 165709 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨4603, prime4603⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime174443 : Nat.Prime 174443 :=
  primeOfLucas 174443 2
    [⟨2, prime2⟩, ⟨87221, prime87221⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime174763 : Nat.Prime 174763 :=
  primeOfLucas 174763 17
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime182821 : Nat.Prime 182821 :=
  primeOfLucas 182821 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime185243 : Nat.Prime 185243 :=
  primeOfLucas 185243 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨4027, prime4027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime185993 : Nat.Prime 185993 :=
  primeOfLucas 185993 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨67, prime67⟩, ⟨347, prime347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime192961 : Nat.Prime 192961 :=
  primeOfLucas 192961 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime198097 : Nat.Prime 198097 :=
  primeOfLucas 198097 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨4127, prime4127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime198593 : Nat.Prime 198593 :=
  primeOfLucas 198593 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨29, prime29⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime210599 : Nat.Prime 210599 :=
  primeOfLucas 210599 7
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨3631, prime3631⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime213641 : Nat.Prime 213641 :=
  primeOfLucas 213641 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime215687 : Nat.Prime 215687 :=
  primeOfLucas 215687 5
    [⟨2, prime2⟩, ⟨107843, prime107843⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime216653 : Nat.Prime 216653 :=
  primeOfLucas 216653 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨54163, prime54163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime224683 : Nat.Prime 224683 :=
  primeOfLucas 224683 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37447, prime37447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime225307 : Nat.Prime 225307 :=
  primeOfLucas 225307 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨12517, prime12517⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime229699 : Nat.Prime 229699 :=
  primeOfLucas 229699 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨1823, prime1823⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime230959 : Nat.Prime 230959 :=
  primeOfLucas 230959 14
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime232681 : Nat.Prime 232681 :=
  primeOfLucas 232681 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime234203 : Nat.Prime 234203 :=
  primeOfLucas 234203 2
    [⟨2, prime2⟩, ⟨117101, prime117101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime281651 : Nat.Prime 281651 :=
  primeOfLucas 281651 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨43, prime43⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime302663 : Nat.Prime 302663 :=
  primeOfLucas 302663 5
    [⟨2, prime2⟩, ⟨41, prime41⟩, ⟨3691, prime3691⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime303643 : Nat.Prime 303643 :=
  primeOfLucas 303643 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5623, prime5623⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime327023 : Nat.Prime 327023 :=
  primeOfLucas 327023 5
    [⟨2, prime2⟩, ⟨113, prime113⟩, ⟨1447, prime1447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime338153 : Nat.Prime 338153 :=
  primeOfLucas 338153 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨983, prime983⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime362953 : Nat.Prime 362953 :=
  primeOfLucas 362953 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨71, prime71⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime374903 : Nat.Prime 374903 :=
  primeOfLucas 374903 7
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨17041, prime17041⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime378011 : Nat.Prime 378011 :=
  primeOfLucas 378011 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨103, prime103⟩, ⟨367, prime367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime384773 : Nat.Prime 384773 :=
  primeOfLucas 384773 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime391679 : Nat.Prime 391679 :=
  primeOfLucas 391679 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨101, prime101⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime405659 : Nat.Prime 405659 :=
  primeOfLucas 405659 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨18439, prime18439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime405871 : Nat.Prime 405871 :=
  primeOfLucas 405871 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨83, prime83⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime416153 : Nat.Prime 416153 :=
  primeOfLucas 416153 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨4729, prime4729⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime425521 : Nat.Prime 425521 :=
  primeOfLucas 425521 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime426331 : Nat.Prime 426331 :=
  primeOfLucas 426331 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨1579, prime1579⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime427877 : Nat.Prime 427877 :=
  primeOfLucas 427877 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨2609, prime2609⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime442243 : Nat.Prime 442243 :=
  primeOfLucas 442243 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩, ⟨311, prime311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime500177 : Nat.Prime 500177 :=
  primeOfLucas 500177 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨727, prime727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime503413 : Nat.Prime 503413 :=
  primeOfLucas 503413 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨461, prime461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime506797 : Nat.Prime 506797 :=
  primeOfLucas 506797 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨157, prime157⟩, ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime515737 : Nat.Prime 515737 :=
  primeOfLucas 515737 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime517129 : Nat.Prime 517129 :=
  primeOfLucas 517129 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨743, prime743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime525313 : Nat.Prime 525313 :=
  primeOfLucas 525313 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime530713 : Nat.Prime 530713 :=
  primeOfLucas 530713 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime534301 : Nat.Prime 534301 :=
  primeOfLucas 534301 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime540961 : Nat.Prime 540961 :=
  primeOfLucas 540961 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime575251 : Nat.Prime 575251 :=
  primeOfLucas 575251 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime593627 : Nat.Prime 593627 :=
  primeOfLucas 593627 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime598501 : Nat.Prime 598501 :=
  primeOfLucas 598501 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime616393 : Nat.Prime 616393 :=
  primeOfLucas 616393 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨1223, prime1223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime631529 : Nat.Prime 631529 :=
  primeOfLucas 631529 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨78941, prime78941⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime635263 : Nat.Prime 635263 :=
  primeOfLucas 635263 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨239, prime239⟩, ⟨443, prime443⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime653651 : Nat.Prime 653651 :=
  primeOfLucas 653651 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨769, prime769⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime654047 : Nat.Prime 654047 :=
  primeOfLucas 654047 5
    [⟨2, prime2⟩, ⟨327023, prime327023⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime658303 : Nat.Prime 658303 :=
  primeOfLucas 658303 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨109717, prime109717⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime763649 : Nat.Prime 763649 :=
  primeOfLucas 763649 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨157, prime157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime847657 : Nat.Prime 847657 :=
  primeOfLucas 847657 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime855739 : Nat.Prime 855739 :=
  primeOfLucas 855739 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime877297 : Nat.Prime 877297 :=
  primeOfLucas 877297 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨373, prime373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1013533 : Nat.Prime 1013533 :=
  primeOfLucas 1013533 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨73, prime73⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1038803 : Nat.Prime 1038803 :=
  primeOfLucas 1038803 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨30553, prime30553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1046659 : Nat.Prime 1046659 :=
  primeOfLucas 1046659 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨174443, prime174443⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1061959 : Nat.Prime 1061959 :=
  primeOfLucas 1061959 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨379, prime379⟩, ⟨467, prime467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1066133 : Nat.Prime 1066133 :=
  primeOfLucas 1066133 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨193, prime193⟩, ⟨1381, prime1381⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1178701 : Nat.Prime 1178701 :=
  primeOfLucas 1178701 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨3929, prime3929⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1195897 : Nat.Prime 1195897 :=
  primeOfLucas 1195897 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨3833, prime3833⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1214573 : Nat.Prime 1214573 :=
  primeOfLucas 1214573 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨303643, prime303643⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1316621 : Nat.Prime 1316621 :=
  primeOfLucas 1316621 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨65831, prime65831⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1323169 : Nat.Prime 1323169 :=
  primeOfLucas 1323169 29
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨179, prime179⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1348541 : Nat.Prime 1348541 :=
  primeOfLucas 1348541 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨67427, prime67427⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1408349 : Nat.Prime 1408349 :=
  primeOfLucas 1408349 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨139, prime139⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1527299 : Nat.Prime 1527299 :=
  primeOfLucas 1527299 2
    [⟨2, prime2⟩, ⟨763649, prime763649⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1556671 : Nat.Prime 1556671 :=
  primeOfLucas 1556671 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨2731, prime2731⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1574681 : Nat.Prime 1574681 :=
  primeOfLucas 1574681 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨39367, prime39367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1725497 : Nat.Prime 1725497 :=
  primeOfLucas 1725497 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨215687, prime215687⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1728323 : Nat.Prime 1728323 :=
  primeOfLucas 1728323 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨50833, prime50833⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1794127 : Nat.Prime 1794127 :=
  primeOfLucas 1794127 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨67, prime67⟩, ⟨4463, prime4463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1802897 : Nat.Prime 1802897 :=
  primeOfLucas 1802897 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨281, prime281⟩, ⟨401, prime401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1909463 : Nat.Prime 1909463 :=
  primeOfLucas 1909463 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨109, prime109⟩, ⟨461, prime461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1916977 : Nat.Prime 1916977 :=
  primeOfLucas 1916977 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨39937, prime39937⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1948129 : Nat.Prime 1948129 :=
  primeOfLucas 1948129 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1999651 : Nat.Prime 1999651 :=
  primeOfLucas 1999651 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13331, prime13331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2072617 : Nat.Prime 2072617 :=
  primeOfLucas 2072617 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2174593 : Nat.Prime 2174593 :=
  primeOfLucas 2174593 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨809, prime809⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2226767 : Nat.Prime 2226767 :=
  primeOfLucas 2226767 5
    [⟨2, prime2⟩, ⟨47, prime47⟩, ⟨23689, prime23689⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2268067 : Nat.Prime 2268067 :=
  primeOfLucas 2268067 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨378011, prime378011⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2371337 : Nat.Prime 2371337 :=
  primeOfLucas 2371337 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨26947, prime26947⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2458949 : Nat.Prime 2458949 :=
  primeOfLucas 2458949 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨36161, prime36161⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2538769 : Nat.Prime 2538769 :=
  primeOfLucas 2538769 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨227, prime227⟩, ⟨233, prime233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2638949 : Nat.Prime 2638949 :=
  primeOfLucas 2638949 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨2671, prime2671⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2640397 : Nat.Prime 2640397 :=
  primeOfLucas 2640397 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨83, prime83⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2768417 : Nat.Prime 2768417 :=
  primeOfLucas 2768417 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨727, prime727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2852249 : Nat.Prime 2852249 :=
  primeOfLucas 2852249 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨31, prime31⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3007481 : Nat.Prime 3007481 :=
  primeOfLucas 3007481 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨467, prime467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3456749 : Nat.Prime 3456749 :=
  primeOfLucas 3456749 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨61, prime61⟩, ⟨457, prime457⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4097063 : Nat.Prime 4097063 :=
  primeOfLucas 4097063 5
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨70639, prime70639⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4258477 : Nat.Prime 4258477 :=
  primeOfLucas 4258477 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨4079, prime4079⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4314913 : Nat.Prime 4314913 :=
  primeOfLucas 4314913 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨6421, prime6421⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4445153 : Nat.Prime 4445153 :=
  primeOfLucas 4445153 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨4481, prime4481⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4981441 : Nat.Prime 4981441 :=
  primeOfLucas 4981441 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5189, prime5189⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4993837 : Nat.Prime 4993837 :=
  primeOfLucas 4993837 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨416153, prime416153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5024717 : Nat.Prime 5024717 :=
  primeOfLucas 5024717 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨79, prime79⟩, ⟨15901, prime15901⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5080081 : Nat.Prime 5080081 :=
  primeOfLucas 5080081 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨61, prime61⟩, ⟨347, prime347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5523481 : Nat.Prime 5523481 :=
  primeOfLucas 5523481 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨67, prime67⟩, ⟨229, prime229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5690317 : Nat.Prime 5690317 :=
  primeOfLucas 5690317 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨173, prime173⟩, ⟨2741, prime2741⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5704499 : Nat.Prime 5704499 :=
  primeOfLucas 5704499 2
    [⟨2, prime2⟩, ⟨2852249, prime2852249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6030677 : Nat.Prime 6030677 :=
  primeOfLucas 6030677 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨73, prime73⟩, ⟨1087, prime1087⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6396799 : Nat.Prime 6396799 :=
  primeOfLucas 6396799 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1066133, prime1066133⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6466853 : Nat.Prime 6466853 :=
  primeOfLucas 6466853 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨230959, prime230959⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6530333 : Nat.Prime 6530333 :=
  primeOfLucas 6530333 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨223, prime223⟩, ⟨7321, prime7321⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7221449 : Nat.Prime 7221449 :=
  primeOfLucas 7221449 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨3019, prime3019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7807049 : Nat.Prime 7807049 :=
  primeOfLucas 7807049 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨163, prime163⟩, ⟨5987, prime5987⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8194127 : Nat.Prime 8194127 :=
  primeOfLucas 8194127 5
    [⟨2, prime2⟩, ⟨4097063, prime4097063⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8602549 : Nat.Prime 8602549 :=
  primeOfLucas 8602549 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨757, prime757⟩, ⟨947, prime947⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9118819 : Nat.Prime 9118819 :=
  primeOfLucas 9118819 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨647, prime647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10155077 : Nat.Prime 10155077 :=
  primeOfLucas 10155077 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2538769, prime2538769⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10474693 : Nat.Prime 10474693 :=
  primeOfLucas 10474693 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨271, prime271⟩, ⟨3221, prime3221⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10567201 : Nat.Prime 10567201 :=
  primeOfLucas 10567201 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10851721 : Nat.Prime 10851721 :=
  primeOfLucas 10851721 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨8221, prime8221⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11404241 : Nat.Prime 11404241 :=
  primeOfLucas 11404241 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨142553, prime142553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11517881 : Nat.Prime 11517881 :=
  primeOfLucas 11517881 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨26177, prime26177⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13074403 : Nat.Prime 13074403 :=
  primeOfLucas 13074403 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨198097, prime198097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13360603 : Nat.Prime 13360603 :=
  primeOfLucas 13360603 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2226767, prime2226767⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14205823 : Nat.Prime 14205823 :=
  primeOfLucas 14205823 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨71, prime71⟩, ⟨33347, prime33347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15152453 : Nat.Prime 15152453 :=
  primeOfLucas 15152453 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨41, prime41⟩, ⟨67, prime67⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15594629 : Nat.Prime 15594629 :=
  primeOfLucas 15594629 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨241, prime241⟩, ⟨2311, prime2311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15767761 : Nat.Prime 15767761 :=
  primeOfLucas 15767761 19
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨65699, prime65699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16250291 : Nat.Prime 16250291 :=
  primeOfLucas 16250291 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨269, prime269⟩, ⟨863, prime863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17033909 : Nat.Prime 17033909 :=
  primeOfLucas 17033909 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨4258477, prime4258477⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17325013 : Nat.Prime 17325013 :=
  primeOfLucas 17325013 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨103, prime103⟩, ⟨107, prime107⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17852677 : Nat.Prime 17852677 :=
  primeOfLucas 17852677 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨691, prime691⟩, ⟨2153, prime2153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18379321 : Nat.Prime 18379321 :=
  primeOfLucas 18379321 23
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨103, prime103⟩, ⟨1487, prime1487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19553663 : Nat.Prime 19553663 :=
  primeOfLucas 19553663 5
    [⟨2, prime2⟩, ⟨59, prime59⟩, ⟨165709, prime165709⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21120383 : Nat.Prime 21120383 :=
  primeOfLucas 21120383 5
    [⟨2, prime2⟩, ⟨563, prime563⟩, ⟨18757, prime18757⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25173179 : Nat.Prime 25173179 :=
  primeOfLucas 25173179 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨31, prime31⟩, ⟨127, prime127⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime28404853 : Nat.Prime 28404853 :=
  primeOfLucas 28404853 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨338153, prime338153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime28706033 : Nat.Prime 28706033 :=
  primeOfLucas 28706033 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1794127, prime1794127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime28990541 : Nat.Prime 28990541 :=
  primeOfLucas 28990541 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨47, prime47⟩, ⟨30841, prime30841⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30282013 : Nat.Prime 30282013 :=
  primeOfLucas 30282013 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨93463, prime93463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30299089 : Nat.Prime 30299089 :=
  primeOfLucas 30299089 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨73, prime73⟩, ⟨8647, prime8647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime32575469 : Nat.Prime 32575469 :=
  primeOfLucas 32575469 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨29, prime29⟩, ⟨16519, prime16519⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33003629 : Nat.Prime 33003629 :=
  primeOfLucas 33003629 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨1178701, prime1178701⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35199781 : Nat.Prime 35199781 :=
  primeOfLucas 35199781 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨401, prime401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36558773 : Nat.Prime 36558773 :=
  primeOfLucas 36558773 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨43, prime43⟩, ⟨12503, prime12503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime39708497 : Nat.Prime 39708497 :=
  primeOfLucas 39708497 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨73, prime73⟩, ⟨33997, prime33997⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42875177 : Nat.Prime 42875177 :=
  primeOfLucas 42875177 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨67, prime67⟩, ⟨1951, prime1951⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47442821 : Nat.Prime 47442821 :=
  primeOfLucas 47442821 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1423, prime1423⟩, ⟨1667, prime1667⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime49164763 : Nat.Prime 49164763 :=
  primeOfLucas 49164763 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨8194127, prime8194127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime53090113 : Nat.Prime 53090113 :=
  primeOfLucas 53090113 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨113, prime113⟩, ⟨2447, prime2447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime53430101 : Nat.Prime 53430101 :=
  primeOfLucas 53430101 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨534301, prime534301⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime57403057 : Nat.Prime 57403057 :=
  primeOfLucas 57403057 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1195897, prime1195897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime57981083 : Nat.Prime 57981083 :=
  primeOfLucas 57981083 2
    [⟨2, prime2⟩, ⟨28990541, prime28990541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime59043433 : Nat.Prime 59043433 :=
  primeOfLucas 59043433 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨50207, prime50207⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime59898367 : Nat.Prime 59898367 :=
  primeOfLucas 59898367 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨33613, prime33613⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime72118729 : Nat.Prime 72118729 :=
  primeOfLucas 72118729 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨127, prime127⟩, ⟨239, prime239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime72589567 : Nat.Prime 72589567 :=
  primeOfLucas 72589567 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨1728323, prime1728323⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime76416449 : Nat.Prime 76416449 :=
  primeOfLucas 76416449 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨67, prime67⟩, ⟨71, prime71⟩, ⟨251, prime251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime86896987 : Nat.Prime 86896987 :=
  primeOfLucas 86896987 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨1316621, prime1316621⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime95110361 : Nat.Prime 95110361 :=
  primeOfLucas 95110361 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨59, prime59⟩, ⟨191, prime191⟩, ⟨211, prime211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime95768689 : Nat.Prime 95768689 :=
  primeOfLucas 95768689 31
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨223, prime223⟩, ⟨389, prime389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime98002601 : Nat.Prime 98002601 :=
  primeOfLucas 98002601 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨61, prime61⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime98133829 : Nat.Prime 98133829 :=
  primeOfLucas 98133829 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨41, prime41⟩, ⟨67, prime67⟩, ⟨229, prime229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime100497979 : Nat.Prime 100497979 :=
  primeOfLucas 100497979 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨509, prime509⟩, ⟨1567, prime1567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime115568177 : Nat.Prime 115568177 :=
  primeOfLucas 115568177 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨41, prime41⟩, ⟨43, prime43⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime115962167 : Nat.Prime 115962167 :=
  primeOfLucas 115962167 5
    [⟨2, prime2⟩, ⟨57981083, prime57981083⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime121519319 : Nat.Prime 121519319 :=
  primeOfLucas 121519319 11
    [⟨2, prime2⟩, ⟨31, prime31⟩, ⟨397, prime397⟩, ⟨4937, prime4937⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime122718437 : Nat.Prime 122718437 :=
  primeOfLucas 122718437 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨677, prime677⟩, ⟨45317, prime45317⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime136319461 : Nat.Prime 136319461 :=
  primeOfLucas 136319461 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨43, prime43⟩, ⟨52837, prime52837⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime140385293 : Nat.Prime 140385293 :=
  primeOfLucas 140385293 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨127, prime127⟩, ⟨2683, prime2683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime152832899 : Nat.Prime 152832899 :=
  primeOfLucas 152832899 2
    [⟨2, prime2⟩, ⟨76416449, prime76416449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime158764691 : Nat.Prime 158764691 :=
  primeOfLucas 158764691 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨2268067, prime2268067⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime173954993 : Nat.Prime 173954993 :=
  primeOfLucas 173954993 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨29, prime29⟩, ⟨374903, prime374903⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime178526771 : Nat.Prime 178526771 :=
  primeOfLucas 178526771 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17852677, prime17852677⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime180201997 : Nat.Prime 180201997 :=
  primeOfLucas 180201997 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨1097, prime1097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime184481113 : Nat.Prime 184481113 :=
  primeOfLucas 184481113 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨83, prime83⟩, ⟨2503, prime2503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime214299889 : Nat.Prime 214299889 :=
  primeOfLucas 214299889 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨405871, prime405871⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime214473433 : Nat.Prime 214473433 :=
  primeOfLucas 214473433 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨67, prime67⟩, ⟨133379, prime133379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime231769777 : Nat.Prime 231769777 :=
  primeOfLucas 231769777 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨103, prime103⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime236173733 : Nat.Prime 236173733 :=
  primeOfLucas 236173733 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨59043433, prime59043433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime261259027 : Nat.Prime 261259027 :=
  primeOfLucas 261259027 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨239, prime239⟩, ⟨1531, prime1531⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime272010961 : Nat.Prime 272010961 :=
  primeOfLucas 272010961 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨3229, prime3229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime286709629 : Nat.Prime 286709629 :=
  primeOfLucas 286709629 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨1038803, prime1038803⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime311570027 : Nat.Prime 311570027 :=
  primeOfLucas 311570027 2
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨149, prime149⟩, ⟨1163, prime1163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime347587949 : Nat.Prime 347587949 :=
  primeOfLucas 347587949 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨86896987, prime86896987⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime364940567 : Nat.Prime 364940567 :=
  primeOfLucas 364940567 5
    [⟨2, prime2⟩, ⟨10103, prime10103⟩, ⟨18061, prime18061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime414938191 : Nat.Prime 414938191 :=
  primeOfLucas 414938191 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨1499, prime1499⟩, ⟨9227, prime9227⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime428483201 : Nat.Prime 428483201 :=
  primeOfLucas 428483201 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨293, prime293⟩, ⟨457, prime457⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime520379897 : Nat.Prime 520379897 :=
  primeOfLucas 520379897 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨631529, prime631529⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime530901131 : Nat.Prime 530901131 :=
  primeOfLucas 530901131 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨53090113, prime53090113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime568210697 : Nat.Prime 568210697 :=
  primeOfLucas 568210697 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨83, prime83⟩, ⟨855739, prime855739⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime602633653 : Nat.Prime 602633653 :=
  primeOfLucas 602633653 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨229, prime229⟩, ⟨5927, prime5927⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime666184021 : Nat.Prime 666184021 :=
  primeOfLucas 666184021 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨109, prime109⟩, ⟨101863, prime101863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime691072861 : Nat.Prime 691072861 :=
  primeOfLucas 691072861 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11517881, prime11517881⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime695773003 : Nat.Prime 695773003 :=
  primeOfLucas 695773003 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨115962167, prime115962167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime715827883 : Nat.Prime 715827883 :=
  primeOfLucas 715827883 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨151, prime151⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime736753891 : Nat.Prime 736753891 :=
  primeOfLucas 736753891 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨109, prime109⟩, ⟨225307, prime225307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime743638477 : Nat.Prime 743638477 :=
  primeOfLucas 743638477 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨2677, prime2677⟩, ⟨3307, prime3307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime916978591 : Nat.Prime 916978591 :=
  primeOfLucas 916978591 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨59, prime59⟩, ⟨5233, prime5233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1043729959 : Nat.Prime 1043729959 :=
  primeOfLucas 1043729959 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨173954993, prime173954993⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1061802263 : Nat.Prime 1061802263 :=
  primeOfLucas 1061802263 5
    [⟨2, prime2⟩, ⟨530901131, prime530901131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1068602021 : Nat.Prime 1068602021 :=
  primeOfLucas 1068602021 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨53430101, prime53430101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1071160627 : Nat.Prime 1071160627 :=
  primeOfLucas 1071160627 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨178526771, prime178526771⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1093308299 : Nat.Prime 1093308299 :=
  primeOfLucas 1093308299 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨73, prime73⟩, ⟨73, prime73⟩, ⟨5399, prime5399⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1093620377 : Nat.Prime 1093620377 :=
  primeOfLucas 1093620377 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨43, prime43⟩, ⟨277, prime277⟩, ⟨499, prime499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1222663193 : Nat.Prime 1222663193 :=
  primeOfLucas 1222663193 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨152832899, prime152832899⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1306623239 : Nat.Prime 1306623239 :=
  primeOfLucas 1306623239 11
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨28404853, prime28404853⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1398316729 : Nat.Prime 1398316729 :=
  primeOfLucas 1398316729 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨1574681, prime1574681⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1445711081 : Nat.Prime 1445711081 :=
  primeOfLucas 1445711081 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨1423, prime1423⟩, ⟨2309, prime2309⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1470213697 : Nat.Prime 1470213697 :=
  primeOfLucas 1470213697 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨29, prime29⟩, ⟨67, prime67⟩, ⟨563, prime563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1715373901 : Nat.Prime 1715373901 :=
  primeOfLucas 1715373901 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨101, prime101⟩, ⟨113, prime113⟩, ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1717060963 : Nat.Prime 1717060963 :=
  primeOfLucas 1717060963 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨607, prime607⟩, ⟨27733, prime27733⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1751768647 : Nat.Prime 1751768647 :=
  primeOfLucas 1751768647 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨59, prime59⟩, ⟨159629, prime159629⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2168311979 : Nat.Prime 2168311979 :=
  primeOfLucas 2168311979 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨41, prime41⟩, ⟨61, prime61⟩, ⟨61927, prime61927⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2507066293 : Nat.Prime 2507066293 :=
  primeOfLucas 2507066293 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨47, prime47⟩, ⟨4445153, prime4445153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2559066073 : Nat.Prime 2559066073 :=
  primeOfLucas 2559066073 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨67, prime67⟩, ⟨83761, prime83761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2755324883 : Nat.Prime 2755324883 :=
  primeOfLucas 2755324883 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨59898367, prime59898367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2761721777 : Nat.Prime 2761721777 :=
  primeOfLucas 2761721777 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨67, prime67⟩, ⟨234203, prime234203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2790467761 : Nat.Prime 2790467761 :=
  primeOfLucas 2790467761 41
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨103, prime103⟩, ⟨157, prime157⟩, ⟨719, prime719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2997507839 : Nat.Prime 2997507839 :=
  primeOfLucas 2997507839 7
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨2423, prime2423⟩, ⟨47581, prime47581⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3555339061 : Nat.Prime 3555339061 :=
  primeOfLucas 3555339061 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨97, prime97⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4345052821 : Nat.Prime 4345052821 :=
  primeOfLucas 4345052821 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨37, prime37⟩, ⟨43, prime43⟩, ⟨1979, prime1979⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4562284561 : Nat.Prime 4562284561 :=
  primeOfLucas 4562284561 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨19, prime19⟩, ⟨229, prime229⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4826612561 : Nat.Prime 4826612561 :=
  primeOfLucas 4826612561 29
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨23, prime23⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4959325597 : Nat.Prime 4959325597 :=
  primeOfLucas 4959325597 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨97, prime97⟩, ⟨185243, prime185243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5074623361 : Nat.Prime 5074623361 :=
  primeOfLucas 5074623361 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨89, prime89⟩, ⟨521, prime521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5272041487 : Nat.Prime 5272041487 :=
  primeOfLucas 5272041487 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨30299089, prime30299089⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5600944757 : Nat.Prime 5600944757 :=
  primeOfLucas 5600944757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨5557, prime5557⟩, ⟨22907, prime22907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5610886573 : Nat.Prime 5610886573 :=
  primeOfLucas 5610886573 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨41, prime41⟩, ⟨11404241, prime11404241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6012271351 : Nat.Prime 6012271351 :=
  primeOfLucas 6012271351 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13360603, prime13360603⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6868243853 : Nat.Prime 6868243853 :=
  primeOfLucas 6868243853 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1717060963, prime1717060963⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6885321581 : Nat.Prime 6885321581 :=
  primeOfLucas 6885321581 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2729, prime2729⟩, ⟨126151, prime126151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8214015391 : Nat.Prime 8214015391 :=
  primeOfLucas 8214015391 30
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨29, prime29⟩, ⟨61, prime61⟩, ⟨22111, prime22111⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9345738209 : Nat.Prime 9345738209 :=
  primeOfLucas 9345738209 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨307, prime307⟩, ⟨317, prime317⟩, ⟨3001, prime3001⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10017360247 : Nat.Prime 10017360247 :=
  primeOfLucas 10017360247 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨72589567, prime72589567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11313277123 : Nat.Prime 11313277123 :=
  primeOfLucas 11313277123 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨23, prime23⟩, ⟨616393, prime616393⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12606615239 : Nat.Prime 12606615239 :=
  primeOfLucas 12606615239 11
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨107, prime107⟩, ⟨167, prime167⟩, ⟨313, prime313⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14296935407 : Nat.Prime 14296935407 :=
  primeOfLucas 14296935407 5
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨8089, prime8089⟩, ⟨67979, prime67979⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15569577209 : Nat.Prime 15569577209 :=
  primeOfLucas 15569577209 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨37, prime37⟩, ⟨2768417, prime2768417⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15736774913 : Nat.Prime 15736774913 :=
  primeOfLucas 15736774913 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨139, prime139⟩, ⟨442243, prime442243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16496998997 : Nat.Prime 16496998997 :=
  primeOfLucas 16496998997 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨53, prime53⟩, ⟨3727, prime3727⟩, ⟨20879, prime20879⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17142571871 : Nat.Prime 17142571871 :=
  primeOfLucas 17142571871 17
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2621, prime2621⟩, ⟨654047, prime654047⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19707683773 : Nat.Prime 19707683773 :=
  primeOfLucas 19707683773 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨281651, prime281651⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19839734921 : Nat.Prime 19839734921 :=
  primeOfLucas 19839734921 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2713, prime2713⟩, ⟨182821, prime182821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22754797097 : Nat.Prime 22754797097 :=
  primeOfLucas 22754797097 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨22277, prime22277⟩, ⟨127681, prime127681⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22850839129 : Nat.Prime 22850839129 :=
  primeOfLucas 22850839129 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨2333, prime2333⟩, ⟨31393, prime31393⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime28778764093 : Nat.Prime 28778764093 :=
  primeOfLucas 28778764093 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨17, prime17⟩, ⟨10851721, prime10851721⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33074236421 : Nat.Prime 33074236421 :=
  primeOfLucas 33074236421 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨229, prime229⟩, ⟨7221449, prime7221449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33863411093 : Nat.Prime 33863411093 :=
  primeOfLucas 33863411093 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨71, prime71⟩, ⟨17033909, prime17033909⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35252080313 : Nat.Prime 35252080313 :=
  primeOfLucas 35252080313 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨23, prime23⟩, ⟨530713, prime530713⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime40824702271 : Nat.Prime 40824702271 :=
  primeOfLucas 40824702271 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨1527299, prime1527299⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime41913070343 : Nat.Prime 41913070343 :=
  primeOfLucas 41913070343 5
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨17, prime17⟩, ⟨947, prime947⟩, ⟨9103, prime9103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime43558990771 : Nat.Prime 43558990771 :=
  primeOfLucas 43558990771 15
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨79, prime79⟩, ⟨18379321, prime18379321⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime46531191151 : Nat.Prime 46531191151 :=
  primeOfLucas 46531191151 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨223, prime223⟩, ⟨51521, prime51521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime70504160627 : Nat.Prime 70504160627 :=
  primeOfLucas 70504160627 2
    [⟨2, prime2⟩, ⟨35252080313, prime35252080313⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime71848008781 : Nat.Prime 71848008781 :=
  primeOfLucas 71848008781 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨67, prime67⟩, ⟨83, prime83⟩, ⟨349, prime349⟩, ⟨617, prime617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime84948746297 : Nat.Prime 84948746297 :=
  primeOfLucas 84948746297 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨101, prime101⟩, ⟨229, prime229⟩, ⟨19961, prime19961⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime97312479361 : Nat.Prime 97312479361 :=
  primeOfLucas 97312479361 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨109, prime109⟩, ⟨24473, prime24473⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime104619052523 : Nat.Prime 104619052523 :=
  primeOfLucas 104619052523 2
    [⟨2, prime2⟩, ⟨71, prime71⟩, ⟨736753891, prime736753891⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime175132692529 : Nat.Prime 175132692529 :=
  primeOfLucas 175132692529 26
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨67, prime67⟩, ⟨577, prime577⟩, ⟨94379, prime94379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime209238105047 : Nat.Prime 209238105047 :=
  primeOfLucas 209238105047 5
    [⟨2, prime2⟩, ⟨104619052523, prime104619052523⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime230972582749 : Nat.Prime 230972582749 :=
  primeOfLucas 230972582749 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨41, prime41⟩, ⟨6199, prime6199⟩, ⟨75731, prime75731⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime275415303169 : Nat.Prime 275415303169 :=
  primeOfLucas 275415303169 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨174763, prime174763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime277811290123 : Nat.Prime 277811290123 :=
  primeOfLucas 277811290123 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨67, prime67⟩, ⟨691072861, prime691072861⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime283880827067 : Nat.Prime 283880827067 :=
  primeOfLucas 283880827067 2
    [⟨2, prime2⟩, ⟨601, prime601⟩, ⟨236173733, prime236173733⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime318538204183 : Nat.Prime 318538204183 :=
  primeOfLucas 318538204183 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨16250291, prime16250291⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime364204675897 : Nat.Prime 364204675897 :=
  primeOfLucas 364204675897 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨151, prime151⟩, ⟨100497979, prime100497979⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime368140581013 : Nat.Prime 368140581013 :=
  primeOfLucas 368140581013 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨12973, prime12973⟩, ⟨38767, prime38767⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime371335727233 : Nat.Prime 371335727233 :=
  primeOfLucas 371335727233 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨73, prime73⟩, ⟨131, prime131⟩, ⟨911, prime911⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime391960891339 : Nat.Prime 391960891339 :=
  primeOfLucas 391960891339 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨733, prime733⟩, ⟨2072617, prime2072617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime394563864677 : Nat.Prime 394563864677 :=
  primeOfLucas 394563864677 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨97, prime97⟩, ⟨14831, prime14831⟩, ⟨68567, prime68567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime456494082799 : Nat.Prime 456494082799 :=
  primeOfLucas 456494082799 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨263, prime263⟩, ⟨373, prime373⟩, ⟨59659, prime59659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime467811806281 : Nat.Prime 467811806281 :=
  primeOfLucas 467811806281 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨71, prime71⟩, ⟨86197, prime86197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime492717674609 : Nat.Prime 492717674609 :=
  primeOfLucas 492717674609 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨61, prime61⟩, ⟨139, prime139⟩, ⟨213641, prime213641⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime517534814903 : Nat.Prime 517534814903 :=
  primeOfLucas 517534814903 10
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨131, prime131⟩, ⟨2371337, prime2371337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime534461301013 : Nat.Prime 534461301013 :=
  primeOfLucas 534461301013 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨52543, prime52543⟩, ⟨847657, prime847657⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime591409108153 : Nat.Prime 591409108153 :=
  primeOfLucas 591409108153 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨8214015391, prime8214015391⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime635300595019 : Nat.Prime 635300595019 :=
  primeOfLucas 635300595019 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨38959, prime38959⟩, ⟨47681, prime47681⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime667055378149 : Nat.Prime 667055378149 :=
  primeOfLucas 667055378149 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨251, prime251⟩, ⟨1049, prime1049⟩, ⟨3461, prime3461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime704710824913 : Nat.Prime 704710824913 :=
  primeOfLucas 704710824913 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨73, prime73⟩, ⟨457, prime457⟩, ⟨8629, prime8629⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1132305928571 : Nat.Prime 1132305928571 :=
  primeOfLucas 1132305928571 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨41, prime41⟩, ⟨2761721777, prime2761721777⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1259036730797 : Nat.Prime 1259036730797 :=
  primeOfLucas 1259036730797 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨43, prime43⟩, ⟨821, prime821⟩, ⟨52757, prime52757⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1759217765581 : Nat.Prime 1759217765581 :=
  primeOfLucas 1759217765581 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨41, prime41⟩, ⟨43, prime43⟩, ⟨5419, prime5419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2264611857143 : Nat.Prime 2264611857143 :=
  primeOfLucas 2264611857143 5
    [⟨2, prime2⟩, ⟨1132305928571, prime1132305928571⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2321986099021 : Nat.Prime 2321986099021 :=
  primeOfLucas 2321986099021 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨179, prime179⟩, ⟨3191, prime3191⟩, ⟨9679, prime9679⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2467211068639 : Nat.Prime 2467211068639 :=
  primeOfLucas 2467211068639 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨197, prime197⟩, ⟨695773003, prime695773003⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2541202380077 : Nat.Prime 2541202380077 :=
  primeOfLucas 2541202380077 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨635300595019, prime635300595019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2792688414613 : Nat.Prime 2792688414613 :=
  primeOfLucas 2792688414613 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨67, prime67⟩, ⟨127, prime127⟩, ⟨127, prime127⟩, ⟨6947, prime6947⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4019204573921 : Nat.Prime 4019204573921 :=
  primeOfLucas 4019204573921 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨135059, prime135059⟩, ⟨185993, prime185993⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4209508589941 : Nat.Prime 4209508589941 :=
  primeOfLucas 4209508589941 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨61, prime61⟩, ⟨79, prime79⟩, ⟨139, prime139⟩, ⟨34913, prime34913⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4343215646437 : Nat.Prime 4343215646437 :=
  primeOfLucas 4343215646437 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨277, prime277⟩, ⟨1306623239, prime1306623239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4662159783067 : Nat.Prime 4662159783067 :=
  primeOfLucas 4662159783067 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨28778764093, prime28778764093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4746181497403 : Nat.Prime 4746181497403 :=
  primeOfLucas 4746181497403 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨46531191151, prime46531191151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4981857697937 : Nat.Prime 4981857697937 :=
  primeOfLucas 4981857697937 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨127, prime127⟩, ⟨337, prime337⟩, ⟨148471, prime148471⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5364759977671 : Nat.Prime 5364759977671 :=
  primeOfLucas 5364759977671 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨2801, prime2801⟩, ⟨1725497, prime1725497⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6211454306149 : Nat.Prime 6211454306149 :=
  primeOfLucas 6211454306149 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨229, prime229⟩, ⟨33521, prime33521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6467232316973 : Nat.Prime 6467232316973 :=
  primeOfLucas 6467232316973 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨230972582749, prime230972582749⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7390441040441 : Nat.Prime 7390441040441 :=
  primeOfLucas 7390441040441 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨593, prime593⟩, ⟨311570027, prime311570027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8988357880501 : Nat.Prime 8988357880501 :=
  primeOfLucas 8988357880501 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨127, prime127⟩, ⟨929, prime929⟩, ⟨50789, prime50789⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9739278030221 : Nat.Prime 9739278030221 :=
  primeOfLucas 9739278030221 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨17, prime17⟩, ⟨67, prime67⟩, ⟨2371, prime2371⟩, ⟨10607, prime10607⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10358269974023 : Nat.Prime 10358269974023 :=
  primeOfLucas 10358269974023 5
    [⟨2, prime2⟩, ⟨313, prime313⟩, ⟨27647, prime27647⟩, ⟨598501, prime598501⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12763660054721 : Nat.Prime 12763660054721 :=
  primeOfLucas 12763660054721 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨139, prime139⟩, ⟨439, prime439⟩, ⟨653651, prime653651⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12836737570021 : Nat.Prime 12836737570021 :=
  primeOfLucas 12836737570021 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨61, prime61⟩, ⟨67, prime67⟩, ⟨575251, prime575251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14780882080883 : Nat.Prime 14780882080883 :=
  primeOfLucas 14780882080883 2
    [⟨2, prime2⟩, ⟨7390441040441, prime7390441040441⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17637260034881 : Nat.Prime 17637260034881 :=
  primeOfLucas 17637260034881 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨97, prime97⟩, ⟨568210697, prime568210697⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18455044087121 : Nat.Prime 18455044087121 :=
  primeOfLucas 18455044087121 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨211, prime211⟩, ⟨1093308299, prime1093308299⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22015687597801 : Nat.Prime 22015687597801 :=
  primeOfLucas 22015687597801 41
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨122718437, prime122718437⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime23219860990211 : Nat.Prime 23219860990211 :=
  primeOfLucas 23219860990211 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2321986099021, prime2321986099021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime23439624889459 : Nat.Prime 23439624889459 :=
  primeOfLucas 23439624889459 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨53, prime53⟩, ⟨2239, prime2239⟩, ⟨1061959, prime1061959⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27500448387413 : Nat.Prime 27500448387413 :=
  primeOfLucas 27500448387413 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨6868243853, prime6868243853⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime28739737348957 : Nat.Prime 28739737348957 :=
  primeOfLucas 28739737348957 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨181, prime181⟩, ⟨1470213697, prime1470213697⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime29179202164993 : Nat.Prime 29179202164993 :=
  primeOfLucas 29179202164993 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨199, prime199⟩, ⟨101501, prime101501⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35510974636607 : Nat.Prime 35510974636607 :=
  primeOfLucas 35510974636607 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨109, prime109⟩, ⟨1741, prime1741⟩, ⟨1909463, prime1909463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36721157293049 : Nat.Prime 36721157293049 :=
  primeOfLucas 36721157293049 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨739, prime739⟩, ⟨971, prime971⟩, ⟨6396799, prime6396799⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime41477353684777 : Nat.Prime 41477353684777 :=
  primeOfLucas 41477353684777 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨15569577209, prime15569577209⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime44090161243087 : Nat.Prime 44090161243087 :=
  primeOfLucas 44090161243087 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨33863411093, prime33863411093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime68726411321627 : Nat.Prime 68726411321627 :=
  primeOfLucas 68726411321627 2
    [⟨2, prime2⟩, ⟨1409, prime1409⟩, ⟨15667, prime15667⟩, ⟨1556671, prime1556671⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime72467579428577 : Nat.Prime 72467579428577 :=
  primeOfLucas 72467579428577 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2264611857143, prime2264611857143⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime74323515777853 : Nat.Prime 74323515777853 :=
  primeOfLucas 74323515777853 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨79, prime79⟩, ⟨109, prime109⟩, ⟨463, prime463⟩, ⟨7433, prime7433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime76119208744309 : Nat.Prime 76119208744309 :=
  primeOfLucas 76119208744309 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨59, prime59⟩, ⟨241, prime241⟩, ⟨4591, prime4591⟩, ⟨97171, prime97171⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime76554648784441 : Nat.Prime 76554648784441 :=
  primeOfLucas 76554648784441 23
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨199, prime199⟩, ⟨1068602021, prime1068602021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime82324334351173 : Nat.Prime 82324334351173 :=
  primeOfLucas 82324334351173 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨210599, prime210599⟩, ⟨32575469, prime32575469⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime103604561604653 : Nat.Prime 103604561604653 :=
  primeOfLucas 103604561604653 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨293, prime293⟩, ⟨38543, prime38543⟩, ⟨99719, prime99719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime126848469231149 : Nat.Prime 126848469231149 :=
  primeOfLucas 126848469231149 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨139, prime139⟩, ⟨1715373901, prime1715373901⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime135905378291239 : Nat.Prime 135905378291239 :=
  primeOfLucas 135905378291239 13
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨181, prime181⟩, ⟨479, prime479⟩, ⟨261259027, prime261259027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime165909414739109 : Nat.Prime 165909414739109 :=
  primeOfLucas 165909414739109 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41477353684777, prime41477353684777⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime178925762979037 : Nat.Prime 178925762979037 :=
  primeOfLucas 178925762979037 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩, ⟨181, prime181⟩, ⟨347587949, prime347587949⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime312753553735781 : Nat.Prime 312753553735781 :=
  primeOfLucas 312753553735781 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨359, prime359⟩, ⟨43558990771, prime43558990771⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime410598520605907 : Nat.Prime 410598520605907 :=
  primeOfLucas 410598520605907 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨83, prime83⟩, ⟨193, prime193⟩, ⟨10531, prime10531⟩, ⟨405659, prime405659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime434805476571463 : Nat.Prime 434805476571463 :=
  primeOfLucas 434805476571463 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨72467579428577, prime72467579428577⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime531455155350809 : Nat.Prime 531455155350809 :=
  primeOfLucas 531455155350809 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨53, prime53⟩, ⟨5074623361, prime5074623361⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime615946323850313 : Nat.Prime 615946323850313 :=
  primeOfLucas 615946323850313 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨227, prime227⟩, ⟨286709629, prime286709629⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime649301712182209 : Nat.Prime 649301712182209 :=
  primeOfLucas 649301712182209 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨73, prime73⟩, ⟨15727, prime15727⟩, ⟨109097, prime109097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime679253585011429 : Nat.Prime 679253585011429 :=
  primeOfLucas 679253585011429 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨577, prime577⟩, ⟨3617, prime3617⟩, ⟨10733, prime10733⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime797060382154241 : Nat.Prime 797060382154241 :=
  primeOfLucas 797060382154241 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨113, prime113⟩, ⟨2755324883, prime2755324883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime911038126645819 : Nat.Prime 911038126645819 :=
  primeOfLucas 911038126645819 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨15137, prime15137⟩, ⟨19553663, prime19553663⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime951088215727633 : Nat.Prime 951088215727633 :=
  primeOfLucas 951088215727633 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨25173179, prime25173179⟩, ⟨25391, prime25391⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1049450347964387 : Nat.Prime 1049450347964387 :=
  primeOfLucas 1049450347964387 2
    [⟨2, prime2⟩, ⟨362953, prime362953⟩, ⟨1445711081, prime1445711081⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1819685607715103 : Nat.Prime 1819685607715103 :=
  primeOfLucas 1819685607715103 5
    [⟨2, prime2⟩, ⟨1087, prime1087⟩, ⟨39631, prime39631⟩, ⟨21120383, prime21120383⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2347377800752541 : Nat.Prime 2347377800752541 :=
  primeOfLucas 2347377800752541 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨23669, prime23669⟩, ⟨45869, prime45869⟩, ⟨108107, prime108107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2386147065182149 : Nat.Prime 2386147065182149 :=
  primeOfLucas 2386147065182149 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37717, prime37717⟩, ⟨5272041487, prime5272041487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2513413129954543 : Nat.Prime 2513413129954543 :=
  primeOfLucas 2513413129954543 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨37, prime37⟩, ⟨281, prime281⟩, ⟨1751768647, prime1751768647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3457622042749267 : Nat.Prime 3457622042749267 :=
  primeOfLucas 3457622042749267 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨82324334351173, prime82324334351173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3830538323149121 : Nat.Prime 3830538323149121 :=
  primeOfLucas 3830538323149121 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨181, prime181⟩, ⟨6012271351, prime6012271351⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5237906129516831 : Nat.Prime 5237906129516831 :=
  primeOfLucas 5237906129516831 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨509, prime509⟩, ⟨3779, prime3779⟩, ⟨16921, prime16921⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5941035366826969 : Nat.Prime 5941035366826969 :=
  primeOfLucas 5941035366826969 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨157, prime157⟩, ⟨22850839129, prime22850839129⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8861085190774909 : Nat.Prime 8861085190774909 :=
  primeOfLucas 8861085190774909 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨1543, prime1543⟩, ⟨2953, prime2953⟩, ⟨593627, prime593627⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9936414793317413 : Nat.Prime 9936414793317413 :=
  primeOfLucas 9936414793317413 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨241, prime241⟩, ⟨491, prime491⟩, ⟨647, prime647⟩, ⟨1046659, prime1046659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15652997156572669 : Nat.Prime 15652997156572669 :=
  primeOfLucas 15652997156572669 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨434805476571463, prime434805476571463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19125556519918081 : Nat.Prime 19125556519918081 :=
  primeOfLucas 19125556519918081 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨61, prime61⟩, ⟨40824702271, prime40824702271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25405167164356129 : Nat.Prime 25405167164356129 :=
  primeOfLucas 25405167164356129 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨379, prime379⟩, ⟨2089, prime2089⟩, ⟨3761, prime3761⟩, ⟨88873, prime88873⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25616878633363933 : Nat.Prime 25616878633363933 :=
  primeOfLucas 25616878633363933 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨283, prime283⟩, ⟨21757, prime21757⟩, ⟨115568177, prime115568177⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36087683221592147 : Nat.Prime 36087683221592147 :=
  primeOfLucas 36087683221592147 2
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨29, prime29⟩, ⟨47, prime47⟩, ⟨456494082799, prime456494082799⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime43702375879584619 : Nat.Prime 43702375879584619 :=
  primeOfLucas 43702375879584619 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨2857, prime2857⟩, ⟨364204675897, prime364204675897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime52016435676012089 : Nat.Prime 52016435676012089 :=
  primeOfLucas 52016435676012089 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨47, prime47⟩, ⟨223, prime223⟩, ⟨919, prime919⟩, ⟨39708497, prime39708497⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime65908223878652851 : Nat.Prime 65908223878652851 :=
  primeOfLucas 65908223878652851 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨59, prime59⟩, ⟨391960891339, prime391960891339⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime70875941522114957 : Nat.Prime 70875941522114957 :=
  primeOfLucas 70875941522114957 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨391679, prime391679⟩, ⟨1222663193, prime1222663193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime85596630163086389 : Nat.Prime 85596630163086389 :=
  primeOfLucas 85596630163086389 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨8293, prime8293⟩, ⟨427877, prime427877⟩, ⟨6030677, prime6030677⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime96758771543686753 : Nat.Prime 96758771543686753 :=
  primeOfLucas 96758771543686753 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨23439624889459, prime23439624889459⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime115978843163158463 : Nat.Prime 115978843163158463 :=
  primeOfLucas 115978843163158463 5
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨71, prime71⟩, ⟨35510974636607, prime35510974636607⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime190635058729632311 : Nat.Prime 190635058729632311 :=
  primeOfLucas 190635058729632311 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨821, prime821⟩, ⟨23219860990211, prime23219860990211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime211183720451069147 : Nat.Prime 211183720451069147 :=
  primeOfLucas 211183720451069147 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨2089, prime2089⟩, ⟨2539, prime2539⟩, ⟨32603, prime32603⟩, ⟨55511, prime55511⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime365883785511434081 : Nat.Prime 365883785511434081 :=
  primeOfLucas 365883785511434081 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨109, prime109⟩, ⟨277, prime277⟩, ⟨6885321581, prime6885321581⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime395449343271917107 : Nat.Prime 395449343271917107 :=
  primeOfLucas 395449343271917107 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨65908223878652851, prime65908223878652851⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime473000157711296729 : Nat.Prime 473000157711296729 :=
  primeOfLucas 473000157711296729 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨107, prime107⟩, ⟨5364759977671, prime5364759977671⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime556338525912325157 : Nat.Prime 556338525912325157 :=
  primeOfLucas 556338525912325157 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨37, prime37⟩, ⟨658303, prime658303⟩, ⟨5704499, prime5704499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime865879967709868583 : Nat.Prime 865879967709868583 :=
  primeOfLucas 865879967709868583 5
    [⟨2, prime2⟩, ⟨30282013, prime30282013⟩, ⟨14296935407, prime14296935407⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime987879984327104437 : Nat.Prime 987879984327104437 :=
  primeOfLucas 987879984327104437 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨277, prime277⟩, ⟨311, prime311⟩, ⟨318538204183, prime318538204183⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1215941700789816239 : Nat.Prime 1215941700789816239 :=
  primeOfLucas 1215941700789816239 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨2347377800752541, prime2347377800752541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1268908473526212307 : Nat.Prime 1268908473526212307 :=
  primeOfLucas 1268908473526212307 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨15443, prime15443⟩, ⟨1348541, prime1348541⟩, ⟨10155077, prime10155077⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1746518852140345553 : Nat.Prime 1746518852140345553 :=
  primeOfLucas 1746518852140345553 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨109, prime109⟩, ⟨211, prime211⟩, ⟨4746181497403, prime4746181497403⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1958784140729258329 : Nat.Prime 1958784140729258329 :=
  primeOfLucas 1958784140729258329 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨223, prime223⟩, ⟨419, prime419⟩, ⟨10289, prime10289⟩, ⟨4993837, prime4993837⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2028509793035342821 : Nat.Prime 2028509793035342821 :=
  primeOfLucas 2028509793035342821 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨50891, prime50891⟩, ⟨137723, prime137723⟩, ⟨229699, prime229699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2035259884744589189 : Nat.Prime 2035259884744589189 :=
  primeOfLucas 2035259884744589189 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨41, prime41⟩, ⟨229, prime229⟩, ⟨209238105047, prime209238105047⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2277152295738815959 : Nat.Prime 2277152295738815959 :=
  primeOfLucas 2277152295738815959 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨151, prime151⟩, ⟨2513413129954543, prime2513413129954543⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2956572086314968059 : Nat.Prime 2956572086314968059 :=
  primeOfLucas 2956572086314968059 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨211183720451069147, prime211183720451069147⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4611545283086450689 : Nat.Prime 4611545283086450689 :=
  primeOfLucas 4611545283086450689 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨151, prime151⟩, ⟨715827883, prime715827883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6912010464887165201 : Nat.Prime 6912010464887165201 :=
  primeOfLucas 6912010464887165201 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨31, prime31⟩, ⟨223, prime223⟩, ⟨59797, prime59797⟩, ⟨2458949, prime2458949⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14396685791950530347 : Nat.Prime 14396685791950530347 :=
  primeOfLucas 14396685791950530347 2
    [⟨2, prime2⟩, ⟨281, prime281⟩, ⟨25616878633363933, prime25616878633363933⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14402030644704405877 : Nat.Prime 14402030644704405877 :=
  primeOfLucas 14402030644704405877 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨29, prime29⟩, ⟨29, prime29⟩, ⟨29, prime29⟩, ⟨193, prime193⟩, ⟨4987, prime4987⟩, ⟨3007481, prime3007481⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18890331057055511701 : Nat.Prime 18890331057055511701 :=
  primeOfLucas 18890331057055511701 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨79, prime79⟩, ⟨797060382154241, prime797060382154241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20302535576419396913 : Nat.Prime 20302535576419396913 :=
  primeOfLucas 20302535576419396913 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1268908473526212307, prime1268908473526212307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime29571380222412571427 : Nat.Prime 29571380222412571427 :=
  primeOfLucas 29571380222412571427 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1071160627, prime1071160627⟩, ⟨1061802263, prime1061802263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime40544859693521152369 : Nat.Prime 40544859693521152369 :=
  primeOfLucas 40544859693521152369 61
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨1916977, prime1916977⟩, ⟨2997507839, prime2997507839⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime95016376135553173181 : Nat.Prime 95016376135553173181 :=
  primeOfLucas 95016376135553173181 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨181, prime181⟩, ⟨2386147065182149, prime2386147065182149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime171857646012809566969 : Nat.Prime 171857646012809566969 :=
  primeOfLucas 171857646012809566969 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨109, prime109⟩, ⟨3457622042749267, prime3457622042749267⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime348083747019367170367 : Nat.Prime 348083747019367170367 :=
  primeOfLucas 348083747019367170367 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨67, prime67⟩, ⟨865879967709868583, prime865879967709868583⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime381364611866507317969 : Nat.Prime 381364611866507317969 :=
  primeOfLucas 381364611866507317969 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩, ⟨36558773, prime36558773⟩, ⟨916978591, prime916978591⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime635283689603233836449 : Nat.Prime 635283689603233836449 :=
  primeOfLucas 635283689603233836449 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨173, prime173⟩, ⟨193, prime193⟩, ⟨1481, prime1481⟩, ⟨30707, prime30707⟩, ⟨13074403, prime13074403⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1453030298001690873541 : Nat.Prime 1453030298001690873541 :=
  primeOfLucas 1453030298001690873541 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨109, prime109⟩, ⟨302663, prime302663⟩, ⟨19839734921, prime19839734921⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2203942033439148343973 : Nat.Prime 2203942033439148343973 :=
  primeOfLucas 2203942033439148343973 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨157, prime157⟩, ⟨85596630163086389, prime85596630163086389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4373689270176379261201 : Nat.Prime 4373689270176379261201 :=
  primeOfLucas 4373689270176379261201 31
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨151, prime151⟩, ⟨1049450347964387, prime1049450347964387⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9444732965601851473921 : Nat.Prime 9444732965601851473921 :=
  primeOfLucas 9444732965601851473921 23
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨37, prime37⟩, ⟨73, prime73⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16571666553574724503627 : Nat.Prime 16571666553574724503627 :=
  primeOfLucas 16571666553574724503627 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨877297, prime877297⟩, ⟨22015687597801, prime22015687597801⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17301770188172462876071 : Nat.Prime 17301770188172462876071 :=
  primeOfLucas 17301770188172462876071 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨743638477, prime743638477⟩, ⟨70504160627, prime70504160627⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20547011704566598999373 : Nat.Prime 20547011704566598999373 :=
  primeOfLucas 20547011704566598999373 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨163, prime163⟩, ⟨77279, prime77279⟩, ⟨14205823, prime14205823⟩, ⟨28706033, prime28706033⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime44185520789894155033573 : Nat.Prime 44185520789894155033573 :=
  primeOfLucas 44185520789894155033573 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨229, prime229⟩, ⟨467, prime467⟩, ⟨37423, prime37423⟩, ⟨94547, prime94547⟩, ⟨198593, prime198593⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime46126981277409499231789 : Nat.Prime 46126981277409499231789 :=
  primeOfLucas 46126981277409499231789 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨89, prime89⟩, ⟨14396685791950530347, prime14396685791950530347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime80054765051966899141081 : Nat.Prime 80054765051966899141081 :=
  primeOfLucas 80054765051966899141081 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨241, prime241⟩, ⟨395449343271917107, prime395449343271917107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime90133566917913517709497 : Nat.Prime 90133566917913517709497 :=
  primeOfLucas 90133566917913517709497 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨127, prime127⟩, ⟨29571380222412571427, prime29571380222412571427⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime117070097457656623005977 : Nat.Prime 117070097457656623005977 :=
  primeOfLucas 117070097457656623005977 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨59, prime59⟩, ⟨103, prime103⟩, ⟨162917, prime162917⟩, ⟨14780882080883, prime14780882080883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime130530323901899210670077 : Nat.Prime 130530323901899210670077 :=
  primeOfLucas 130530323901899210670077 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨151, prime151⟩, ⟨12606615239, prime12606615239⟩, ⟨17142571871, prime17142571871⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime142406868765525436670617 : Nat.Prime 142406868765525436670617 :=
  primeOfLucas 142406868765525436670617 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨67, prime67⟩, ⟨73, prime73⟩, ⟨431, prime431⟩, ⟨312753553735781, prime312753553735781⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime205029756450041352518809 : Nat.Prime 205029756450041352518809 :=
  primeOfLucas 205029756450041352518809 33
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨53, prime53⟩, ⟨349, prime349⟩, ⟨3797, prime3797⟩, ⟨12161, prime12161⟩, ⟨158764691, prime158764691⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime414194958733796530899181 : Nat.Prime 414194958733796530899181 :=
  primeOfLucas 414194958733796530899181 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨61, prime61⟩, ⟨199, prime199⟩, ⟨425521, prime425521⟩, ⟨9345738209, prime9345738209⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime604462909806215075725313 : Nat.Prime 604462909806215075725313 :=
  primeOfLucas 604462909806215075725313 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨79, prime79⟩, ⟨8191, prime8191⟩, ⟨121369, prime121369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime776729668507005203702993 : Nat.Prime 776729668507005203702993 :=
  primeOfLucas 776729668507005203702993 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨5119, prime5119⟩, ⟨43702375879584619, prime43702375879584619⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2050297564500413525188091 : Nat.Prime 2050297564500413525188091 :=
  primeOfLucas 2050297564500413525188091 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨205029756450041352518809, prime205029756450041352518809⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4863770008586469148804717 : Nat.Prime 4863770008586469148804717 :=
  primeOfLucas 4863770008586469148804717 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1321, prime1321⟩, ⟨47442821, prime47442821⟩, ⟨6467232316973, prime6467232316973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5951631966296685834686149 : Nat.Prime 5951631966296685834686149 :=
  primeOfLucas 5951631966296685834686149 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨139, prime139⟩, ⟨139, prime139⟩, ⟨5419, prime5419⟩, ⟨36721157293049, prime36721157293049⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9716134201585679932947173 : Nat.Prime 9716134201585679932947173 :=
  primeOfLucas 9716134201585679932947173 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨163, prime163⟩, ⟨223, prime223⟩, ⟨162751, prime162751⟩, ⟨410598520605907, prime410598520605907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17059410504738323992180849 : Nat.Prime 17059410504738323992180849 :=
  primeOfLucas 17059410504738323992180849 37
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨43, prime43⟩, ⟨127, prime127⟩, ⟨337, prime337⟩, ⟨635263, prime635263⟩, ⟨364940567, prime364940567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime49822599763422511139313971 : Nat.Prime 49822599763422511139313971 :=
  primeOfLucas 49822599763422511139313971 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨8602549, prime8602549⟩, ⟨15652997156572669, prime15652997156572669⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime61419843797108821994684149 : Nat.Prime 61419843797108821994684149 :=
  primeOfLucas 61419843797108821994684149 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨57403057, prime57403057⟩, ⟨1819685607715103, prime1819685607715103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime65609522064013232806018913 : Nat.Prime 65609522064013232806018913 :=
  primeOfLucas 65609522064013232806018913 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2050297564500413525188091, prime2050297564500413525188091⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime139335546032913681584758997 : Nat.Prime 139335546032913681584758997 :=
  primeOfLucas 139335546032913681584758997 12
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨31, prime31⟩, ⟨47, prime47⟩, ⟨97, prime97⟩, ⟨30137, prime30137⟩, ⟨68726411321627, prime68726411321627⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime275700717951546566946854497 : Nat.Prime 275700717951546566946854497 :=
  primeOfLucas 275700717951546566946854497 30
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨46027, prime46027⟩, ⟨36087683221592147, prime36087683221592147⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime408946876729703992293841657 : Nat.Prime 408946876729703992293841657 :=
  primeOfLucas 408946876729703992293841657 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨31, prime31⟩, ⟨47, prime47⟩, ⟨190635058729632311, prime190635058729632311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime979593335915791354913977669 : Nat.Prime 979593335915791354913977669 :=
  primeOfLucas 979593335915791354913977669 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨229, prime229⟩, ⟨21773, prime21773⟩, ⟨70875941522114957, prime70875941522114957⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1487840558911519281039078769 : Nat.Prime 1487840558911519281039078769 :=
  primeOfLucas 1487840558911519281039078769 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨79, prime79⟩, ⟨547, prime547⟩, ⟨617, prime617⟩, ⟨9936414793317413, prime9936414793317413⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4008113074446158342799508343 : Nat.Prime 4008113074446158342799508343 :=
  primeOfLucas 4008113074446158342799508343 5
    [⟨2, prime2⟩, ⟨31, prime31⟩, ⟨33003629, prime33003629⟩, ⟨1958784140729258329, prime1958784140729258329⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5869376905485132040632918197 : Nat.Prime 5869376905485132040632918197 :=
  primeOfLucas 5869376905485132040632918197 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨98257, prime98257⟩, ⟨35199781, prime35199781⟩, ⟨4662159783067, prime4662159783067⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime215656329382891550920192462661 : Nat.Prime 215656329382891550920192462661 :=
  primeOfLucas 215656329382891550920192462661 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨797, prime797⟩, ⟨80054765051966899141081, prime80054765051966899141081⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime378791300027089635677652285973 : Nat.Prime 378791300027089635677652285973 :=
  primeOfLucas 378791300027089635677652285973 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨47, prime47⟩, ⟨107, prime107⟩, ⟨193, prime193⟩, ⟨283, prime283⟩, ⟨5024717, prime5024717⟩, ⟨2541202380077, prime2541202380077⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime449329386292232535250647435097 : Nat.Prime 449329386292232535250647435097 :=
  primeOfLucas 449329386292232535250647435097 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨19, prime19⟩, ⟨677, prime677⟩, ⟨5690317, prime5690317⟩, ⟨15767761, prime15767761⟩, ⟨136319461, prime136319461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3387313230643507469385836187821 : Nat.Prime 3387313230643507469385836187821 :=
  primeOfLucas 3387313230643507469385836187821 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨227, prime227⟩, ⟨1487, prime1487⟩, ⟨17301770188172462876071, prime17301770188172462876071⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4440229063165570528694341031719 : Nat.Prime 4440229063165570528694341031719 :=
  primeOfLucas 4440229063165570528694341031719 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨22754797097, prime22754797097⟩, ⟨2956572086314968059, prime2956572086314968059⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5911006068858460555469061379709 : Nat.Prime 5911006068858460555469061379709 :=
  primeOfLucas 5911006068858460555469061379709 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨121519319, prime121519319⟩, ⟨214299889, prime214299889⟩, ⟨2467211068639, prime2467211068639⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6127581899703807800001946665349 : Nat.Prime 6127581899703807800001946665349 :=
  primeOfLucas 6127581899703807800001946665349 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨277, prime277⟩, ⟨49822599763422511139313971, prime49822599763422511139313971⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15704900959651293774270521395753 : Nat.Prime 15704900959651293774270521395753 :=
  primeOfLucas 15704900959651293774270521395753 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨67, prime67⟩, ⟨1831, prime1831⟩, ⟨1999651, prime1999651⟩, ⟨115978843163158463, prime115978843163158463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18478609113710122023550126425157 : Nat.Prime 18478609113710122023550126425157 :=
  primeOfLucas 18478609113710122023550126425157 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨37, prime37⟩, ⟨73, prime73⟩, ⟨1667, prime1667⟩, ⟨4314913, prime4314913⟩, ⟨911038126645819, prime911038126645819⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31493903901362243745084560283751 : Nat.Prime 31493903901362243745084560283751 :=
  primeOfLucas 31493903901362243745084560283751 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨534461301013, prime534461301013⟩, ⟨5237906129516831, prime5237906129516831⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime316385133864526853932609995412471 : Nat.Prime 316385133864526853932609995412471 :=
  primeOfLucas 316385133864526853932609995412471 15
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨4909, prime4909⟩, ⟨5503, prime5503⟩, ⟨20547011704566598999373, prime20547011704566598999373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7414403600804771119435372209419407 : Nat.Prime 7414403600804771119435372209419407 :=
  primeOfLucas 7414403600804771119435372209419407 17
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨2507066293, prime2507066293⟩, ⟨277811290123, prime277811290123⟩, ⟨591409108153, prime591409108153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21535805979875847804128272826013997 : Nat.Prime 21535805979875847804128272826013997 :=
  primeOfLucas 21535805979875847804128272826013997 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨181, prime181⟩, ⟨229, prime229⟩, ⟨25601, prime25601⟩, ⟨67763, prime67763⟩, ⟨1214573, prime1214573⟩, ⟨2168311979, prime2168311979⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25564774360363212740382247547878573 : Nat.Prime 25564774360363212740382247547878573 :=
  primeOfLucas 25564774360363212740382247547878573 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨193, prime193⟩, ⟨1033, prime1033⟩, ⟨4863770008586469148804717, prime4863770008586469148804717⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime104167755499168696693743867494211841 : Nat.Prime 104167755499168696693743867494211841 :=
  primeOfLucas 104167755499168696693743867494211841 39
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨271, prime271⟩, ⟨426331, prime426331⟩, ⟨5600944757, prime5600944757⟩, ⟨517534814903, prime517534814903⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3194753987813988499397428643895659569 : Nat.Prime 3194753987813988499397428643895659569 :=
  primeOfLucas 3194753987813988499397428643895659569 23
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨53, prime53⟩, ⟨224683, prime224683⟩, ⟨61419843797108821994684149, prime61419843797108821994684149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5150313398606574060240971858429891941 : Nat.Prime 5150313398606574060240971858429891941 :=
  primeOfLucas 5150313398606574060240971858429891941 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨223, prime223⟩, ⟨283, prime283⟩, ⟨709, prime709⟩, ⟨22279, prime22279⟩, ⟨1043729959, prime1043729959⟩, ⟨27500448387413, prime27500448387413⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime160424431077002264062096989541127529709 : Nat.Prime 160424431077002264062096989541127529709 :=
  primeOfLucas 160424431077002264062096989541127529709 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨419, prime419⟩, ⟨1327, prime1327⟩, ⟨1323169, prime1323169⟩, ⟨4981441, prime4981441⟩, ⟨1215941700789816239, prime1215941700789816239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1251163891299967635860272509229764287909 : Nat.Prime 1251163891299967635860272509229764287909 :=
  primeOfLucas 1251163891299967635860272509229764287909 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨139, prime139⟩, ⟨506797, prime506797⟩, ⟨4440229063165570528694341031719, prime4440229063165570528694341031719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1824266557538578174916103390028454586929 : Nat.Prime 1824266557538578174916103390028454586929 :=
  primeOfLucas 1824266557538578174916103390028454586929 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨1459, prime1459⟩, ⟨316385133864526853932609995412471, prime316385133864526853932609995412471⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2051578171773176819980341786115542776977 : Nat.Prime 2051578171773176819980341786115542776977 :=
  primeOfLucas 2051578171773176819980341786115542776977 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1103, prime1103⟩, ⟨6466853, prime6466853⟩, ⟨44090161243087, prime44090161243087⟩, ⟨135905378291239, prime135905378291239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2314366535572034612234544533098154743897 : Nat.Prime 2314366535572034612234544533098154743897 :=
  primeOfLucas 2314366535572034612234544533098154743897 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨229, prime229⟩, ⟨2609, prime2609⟩, ⟨144709, prime144709⟩, ⟨65609522064013232806018913, prime65609522064013232806018913⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3477396520339709531699943780276325113101 : Nat.Prime 3477396520339709531699943780276325113101 :=
  primeOfLucas 3477396520339709531699943780276325113101 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨271, prime271⟩, ⟨95089, prime95089⟩, ⟨98133829, prime98133829⟩, ⟨11313277123, prime11313277123⟩, ⟨41913070343, prime41913070343⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime106646454159157789533685339377679881781493 : Nat.Prime 106646454159157789533685339377679881781493 :=
  primeOfLucas 106646454159157789533685339377679881781493 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨181, prime181⟩, ⟨2113, prime2113⟩, ⟨62219, prime62219⟩, ⟨414938191, prime414938191⟩, ⟨20302535576419396913, prime20302535576419396913⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2408840984250243046611173150925486103064449 : Nat.Prime 2408840984250243046611173150925486103064449 :=
  primeOfLucas 2408840984250243046611173150925486103064449 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩, ⟨233, prime233⟩, ⟨3607, prime3607⟩, ⟨31493903901362243745084560283751, prime31493903901362243745084560283751⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2705981985587527191852752325795076108854553 : Nat.Prime 2705981985587527191852752325795076108854553 :=
  primeOfLucas 2705981985587527191852752325795076108854553 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨223, prime223⟩, ⟨216653, prime216653⟩, ⟨2174593, prime2174593⟩, ⟨10358269974023, prime10358269974023⟩, ⟨103604561604653, prime103604561604653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime225486428396474227112409054380791819318562873 : Nat.Prime 225486428396474227112409054380791819318562873 :=
  primeOfLucas 225486428396474227112409054380791819318562873 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨241, prime241⟩, ⟨29179202164993, prime29179202164993⟩, ⟨4008113074446158342799508343, prime4008113074446158342799508343⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime257041969786299801620663646656146078006601759 : Nat.Prime 257041969786299801620663646656146078006601759 :=
  primeOfLucas 257041969786299801620663646656146078006601759 13
    [⟨2, prime2⟩, ⟨281, prime281⟩, ⟨2851, prime2851⟩, ⟨160424431077002264062096989541127529709, prime160424431077002264062096989541127529709⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2099073106303095025303885460879717918033130293 : Nat.Prime 2099073106303095025303885460879717918033130293 :=
  primeOfLucas 2099073106303095025303885460879717918033130293 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨59, prime59⟩, ⟨199, prime199⟩, ⟨1447, prime1447⟩, ⟨9118819, prime9118819⟩, ⟨3387313230643507469385836187821, prime3387313230643507469385836187821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2854495385411919762116496381035264358442074113 : Nat.Prime 2854495385411919762116496381035264358442074113 :=
  primeOfLucas 2854495385411919762116496381035264358442074113 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨151, prime151⟩, ⟨601, prime601⟩, ⟨1801, prime1801⟩, ⟨100801, prime100801⟩, ⟨10567201, prime10567201⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime114193878466223527772144221955949216864968539889 : Nat.Prime 114193878466223527772144221955949216864968539889 :=
  primeOfLucas 114193878466223527772144221955949216864968539889 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨1213, prime1213⟩, ⟨49164763, prime49164763⟩, ⟨10017360247, prime10017360247⟩, ⟨46126981277409499231789, prime46126981277409499231789⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime182687704666362864775461208552445184771578920961 : Nat.Prime 182687704666362864775461208552445184771578920961 :=
  primeOfLucas 182687704666362864775461208552445184771578920961 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨313, prime313⟩, ⟨1249, prime1249⟩, ⟨1613, prime1613⟩, ⟨3121, prime3121⟩, ⟨21841, prime21841⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11692013098647223345629483497433542615764159168513 : Nat.Prime 11692013098647223345629483497433542615764159168513 :=
  primeOfLucas 11692013098647223345629483497433542615764159168513 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨163, prime163⟩, ⟨87211, prime87211⟩, ⟨135433, prime135433⟩, ⟨272010961, prime272010961⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime178325724886188112393573476458482965256782477560753 : Nat.Prime 178325724886188112393573476458482965256782477560753 :=
  primeOfLucas 178325724886188112393573476458482965256782477560753 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨211, prime211⟩, ⟨283880827067, prime283880827067⟩, ⟨4019204573921, prime4019204573921⟩, ⟨348083747019367170367, prime348083747019367170367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime867988564747274927163124868127898657976489313137639569 : Nat.Prime 867988564747274927163124868127898657976489313137639569 :=
  primeOfLucas 867988564747274927163124868127898657976489313137639569 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨31, prime31⟩, ⟨113, prime113⟩, ⟨151, prime151⟩, ⟨257041969786299801620663646656146078006601759, prime257041969786299801620663646656146078006601759⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6920400848110359047653995057624941367485834954585997077 : Nat.Prime 6920400848110359047653995057624941367485834954585997077 :=
  primeOfLucas 6920400848110359047653995057624941367485834954585997077 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨137, prime137⟩, ⟨211, prime211⟩, ⟨165909414739109, prime165909414739109⟩, ⟨25405167164356129, prime25405167164356129⟩, ⟨2028509793035342821, prime2028509793035342821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1008116715344410461444141839610180239223178503751442552629 : Nat.Prime 1008116715344410461444141839610180239223178503751442552629 :=
  primeOfLucas 1008116715344410461444141839610180239223178503751442552629 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨199, prime199⟩, ⟨631, prime631⟩, ⟨60293, prime60293⟩, ⟨1802897, prime1802897⟩, ⟨2051578171773176819980341786115542776977, prime2051578171773176819980341786115542776977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime100319871877063413185018007465640733935158188658416446422313 : Nat.Prime 100319871877063413185018007465640733935158188658416446422313 :=
  primeOfLucas 100319871877063413185018007465640733935158188658416446422313 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨517129, prime517129⟩, ⟨428483201, prime428483201⟩, ⟨2314366535572034612234544533098154743897, prime2314366535572034612234544533098154743897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9593963676285821579895400611891812054374771943664575363659273 : Nat.Prime 9593963676285821579895400611891812054374771943664575363659273 :=
  primeOfLucas 9593963676285821579895400611891812054374771943664575363659273 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨16496998997, prime16496998997⟩, ⟨2277152295738815959, prime2277152295738815959⟩, ⟨5869376905485132040632918197, prime5869376905485132040632918197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime44330544153812472562387530302993597418712010163095512613990869 : Nat.Prime 44330544153812472562387530302993597418712010163095512613990869 :=
  primeOfLucas 44330544153812472562387530302993597418712010163095512613990869 14
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨277, prime277⟩, ⟨3491, prime3491⟩, ⟨16571666553574724503627, prime16571666553574724503627⟩, ⟨5911006068858460555469061379709, prime5911006068858460555469061379709⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime62728037516756258715574777675141252652561861165291767427250856249 : Nat.Prime 62728037516756258715574777675141252652561861165291767427250856249 :=
  primeOfLucas 62728037516756258715574777675141252652561861165291767427250856249 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨61, prime61⟩, ⟨79, prime79⟩, ⟨19139, prime19139⟩, ⟨5610886573, prime5610886573⟩, ⟨97312479361, prime97312479361⟩, ⟨7414403600804771119435372209419407, prime7414403600804771119435372209419407⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3533694129556768659166595001485837028996511802181406170435598282024550401 : Nat.Prime 3533694129556768659166595001485837028996511802181406170435598282024550401 :=
  primeOfLucas 3533694129556768659166595001485837028996511802181406170435598282024550401 37
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨17, prime17⟩, ⟨31, prime31⟩, ⟨41, prime41⟩, ⟨61, prime61⟩, ⟨151, prime151⟩, ⟨241, prime241⟩, ⟨331, prime331⟩, ⟨1321, prime1321⟩, ⟨61681, prime61681⟩, ⟨4562284561, prime4562284561⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7778262174697629363453785911921127017017123583828869656300351035087381155797 : Nat.Prime 7778262174697629363453785911921127017017123583828869656300351035087381155797 :=
  primeOfLucas 7778262174697629363453785911921127017017123583828869656300351035087381155797 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨271, prime271⟩, ⟨1693, prime1693⟩, ⟨67567, prime67567⟩, ⟨62728037516756258715574777675141252652561861165291767427250856249, prime62728037516756258715574777675141252652561861165291767427250856249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def factors2 : List PrimeFactor :=
  [⟨5, prime5⟩]

theorem exclude2 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 2 + 1) (hqd : q ∣ 2 ^ 2 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 2 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors2 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors6 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩]

theorem exclude6 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 6 + 1) (hqd : q ∣ 2 ^ 6 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 6 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors6 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors14 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩]

theorem exclude14 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 14 + 1) (hqd : q ∣ 2 ^ 14 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 14 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors14 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors26 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨1613, prime1613⟩]

theorem exclude26 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 26 + 1) (hqd : q ∣ 2 ^ 26 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 26 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors26 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors38 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨229, prime229⟩, ⟨457, prime457⟩, ⟨525313, prime525313⟩]

theorem exclude38 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 38 + 1) (hqd : q ∣ 2 ^ 38 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 38 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors38 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors42 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨1429, prime1429⟩, ⟨14449, prime14449⟩]

theorem exclude42 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 42 + 1) (hqd : q ∣ 2 ^ 42 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 42 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors42 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors62 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨5581, prime5581⟩, ⟨8681, prime8681⟩, ⟨49477, prime49477⟩, ⟨384773, prime384773⟩]

theorem exclude62 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 62 + 1) (hqd : q ∣ 2 ^ 62 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 62 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors62 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors74 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨149, prime149⟩, ⟨593, prime593⟩, ⟨184481113, prime184481113⟩, ⟨231769777, prime231769777⟩]

theorem exclude74 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 74 + 1) (hqd : q ∣ 2 ^ 74 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 74 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors74 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors78 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨313, prime313⟩, ⟨1249, prime1249⟩, ⟨1613, prime1613⟩, ⟨3121, prime3121⟩, ⟨21841, prime21841⟩]

theorem exclude78 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 78 + 1) (hqd : q ∣ 2 ^ 78 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 78 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors78 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors86 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨173, prime173⟩, ⟨101653, prime101653⟩, ⟨500177, prime500177⟩, ⟨1759217765581, prime1759217765581⟩]

theorem exclude86 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 86 + 1) (hqd : q ∣ 2 ^ 86 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 86 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors86 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors98 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨197, prime197⟩, ⟨19707683773, prime19707683773⟩, ⟨4981857697937, prime4981857697937⟩]

theorem exclude98 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 98 + 1) (hqd : q ∣ 2 ^ 98 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 98 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors98 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors114 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨229, prime229⟩, ⟨457, prime457⟩, ⟨131101, prime131101⟩, ⟨160969, prime160969⟩, ⟨525313, prime525313⟩, ⟨275415303169, prime275415303169⟩]

theorem exclude114 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 114 + 1) (hqd : q ∣ 2 ^ 114 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 114 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors114 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors122 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨733, prime733⟩, ⟨1709, prime1709⟩, ⟨3456749, prime3456749⟩, ⟨368140581013, prime368140581013⟩, ⟨667055378149, prime667055378149⟩]

theorem exclude122 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 122 + 1) (hqd : q ∣ 2 ^ 122 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 122 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors122 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors134 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨269, prime269⟩, ⟨15152453, prime15152453⟩, ⟨42875177, prime42875177⟩, ⟨2559066073, prime2559066073⟩, ⟨9739278030221, prime9739278030221⟩]

theorem exclude134 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 134 + 1) (hqd : q ∣ 2 ^ 134 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 134 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors134 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors146 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨293, prime293⟩, ⟨9929, prime9929⟩, ⟨649301712182209, prime649301712182209⟩, ⟨9444732965601851473921, prime9444732965601851473921⟩]

theorem exclude146 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 146 + 1) (hqd : q ∣ 2 ^ 146 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 146 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors146 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors158 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨317, prime317⟩, ⟨381364611866507317969, prime381364611866507317969⟩, ⟨604462909806215075725313, prime604462909806215075725313⟩]

theorem exclude158 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 158 + 1) (hqd : q ∣ 2 ^ 158 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 158 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors158 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors182 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨53, prime53⟩, ⟨113, prime113⟩, ⟨157, prime157⟩, ⟨1093, prime1093⟩, ⟨1093, prime1093⟩, ⟨1613, prime1613⟩, ⟨4733, prime4733⟩, ⟨8861085190774909, prime8861085190774909⟩, ⟨556338525912325157, prime556338525912325157⟩]

theorem exclude182 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 182 + 1) (hqd : q ∣ 2 ^ 182 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 182 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors182 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors186 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨373, prime373⟩, ⟨5581, prime5581⟩, ⟨8681, prime8681⟩, ⟨49477, prime49477⟩, ⟨384773, prime384773⟩, ⟨951088215727633, prime951088215727633⟩, ⟨4611545283086450689, prime4611545283086450689⟩]

theorem exclude186 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 186 + 1) (hqd : q ∣ 2 ^ 186 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 186 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors186 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors194 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨389, prime389⟩, ⟨3881, prime3881⟩, ⟨4657, prime4657⟩, ⟨5821, prime5821⟩, ⟨3555339061, prime3555339061⟩, ⟨4959325597, prime4959325597⟩, ⟨394563864677, prime394563864677⟩, ⟨17637260034881, prime17637260034881⟩]

theorem exclude194 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 194 + 1) (hqd : q ∣ 2 ^ 194 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 194 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors194 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors206 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨41201, prime41201⟩, ⟨17325013, prime17325013⟩, ⟨520379897, prime520379897⟩, ⟨473000157711296729, prime473000157711296729⟩, ⟨117070097457656623005977, prime117070097457656623005977⟩]

theorem exclude206 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 206 + 1) (hqd : q ∣ 2 ^ 206 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 206 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors206 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors218 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨5669, prime5669⟩, ⟨666184021, prime666184021⟩, ⟨74323515777853, prime74323515777853⟩, ⟨1746518852140345553, prime1746518852140345553⟩, ⟨171857646012809566969, prime171857646012809566969⟩]

theorem exclude218 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 218 + 1) (hqd : q ∣ 2 ^ 218 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 218 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors218 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors222 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨149, prime149⟩, ⟨593, prime593⟩, ⟨3109, prime3109⟩, ⟨184481113, prime184481113⟩, ⟨231769777, prime231769777⟩, ⟨1398316729, prime1398316729⟩, ⟨4345052821, prime4345052821⟩, ⟨1453030298001690873541, prime1453030298001690873541⟩]

theorem exclude222 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 222 + 1) (hqd : q ∣ 2 ^ 222 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 222 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors222 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors254 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨509, prime509⟩, ⟨18797, prime18797⟩, ⟨26417, prime26417⟩, ⟨72118729, prime72118729⟩, ⟨140385293, prime140385293⟩, ⟨2792688414613, prime2792688414613⟩, ⟨8988357880501, prime8988357880501⟩, ⟨90133566917913517709497, prime90133566917913517709497⟩]

theorem exclude254 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 254 + 1) (hqd : q ∣ 2 ^ 254 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 254 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors254 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors258 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨173, prime173⟩, ⟨17029, prime17029⟩, ⟨46957, prime46957⟩, ⟨101653, prime101653⟩, ⟨500177, prime500177⟩, ⟨1759217765581, prime1759217765581⟩, ⟨96758771543686753, prime96758771543686753⟩, ⟨5951631966296685834686149, prime5951631966296685834686149⟩]

theorem exclude258 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 258 + 1) (hqd : q ∣ 2 ^ 258 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 258 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors258 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors266 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨229, prime229⟩, ⟨457, prime457⟩, ⟨1597, prime1597⟩, ⟨2129, prime2129⟩, ⟨525313, prime525313⟩, ⟨126848469231149, prime126848469231149⟩, ⟨679253585011429, prime679253585011429⟩, ⟨449329386292232535250647435097, prime449329386292232535250647435097⟩]

theorem exclude266 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 266 + 1) (hqd : q ∣ 2 ^ 266 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 266 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors266 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors278 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨557, prime557⟩, ⟨1408349, prime1408349⟩, ⟨15736774913, prime15736774913⟩, ⟨492717674609, prime492717674609⟩, ⟨12763660054721, prime12763660054721⟩, ⟨1251163891299967635860272509229764287909, prime1251163891299967635860272509229764287909⟩]

theorem exclude278 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 278 + 1) (hqd : q ∣ 2 ^ 278 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 278 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors278 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors294 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨197, prime197⟩, ⟨1429, prime1429⟩, ⟨14449, prime14449⟩, ⟨540961, prime540961⟩, ⟨19707683773, prime19707683773⟩, ⟨4981857697937, prime4981857697937⟩, ⟨40544859693521152369, prime40544859693521152369⟩, ⟨17059410504738323992180849, prime17059410504738323992180849⟩]

theorem exclude294 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 294 + 1) (hqd : q ∣ 2 ^ 294 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 294 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors294 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors302 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨4373689270176379261201, prime4373689270176379261201⟩, ⟨130530323901899210670077, prime130530323901899210670077⟩, ⟨2854495385411919762116496381035264358442074113, prime2854495385411919762116496381035264358442074113⟩]

theorem exclude302 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 302 + 1) (hqd : q ∣ 2 ^ 302 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 302 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors302 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors314 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨2790467761, prime2790467761⟩, ⟨5941035366826969, prime5941035366826969⟩, ⟨2203942033439148343973, prime2203942033439148343973⟩, ⟨182687704666362864775461208552445184771578920961, prime182687704666362864775461208552445184771578920961⟩]

theorem exclude314 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 314 + 1) (hqd : q ∣ 2 ^ 314 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 314 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors314 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors326 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨653, prime653⟩, ⟨9781, prime9781⟩, ⟨7807049, prime7807049⟩, ⟨4826612561, prime4826612561⟩, ⟨9716134201585679932947173, prime9716134201585679932947173⟩, ⟨11692013098647223345629483497433542615764159168513, prime11692013098647223345629483497433542615764159168513⟩]

theorem exclude326 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 326 + 1) (hqd : q ∣ 2 ^ 326 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 326 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors326 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors338 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨677, prime677⟩, ⟨1613, prime1613⟩, ⟨180201997, prime180201997⟩, ⟨1259036730797, prime1259036730797⟩, ⟨615946323850313, prime615946323850313⟩, ⟨408946876729703992293841657, prime408946876729703992293841657⟩, ⟨215656329382891550920192462661, prime215656329382891550920192462661⟩]

theorem exclude338 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 338 + 1) (hqd : q ∣ 2 ^ 338 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 338 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors338 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors362 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨9413, prime9413⟩, ⟨28739737348957, prime28739737348957⟩, ⟨178925762979037, prime178925762979037⟩, ⟨3830538323149121, prime3830538323149121⟩, ⟨95016376135553173181, prime95016376135553173181⟩, ⟨106646454159157789533685339377679881781493, prime106646454159157789533685339377679881781493⟩]

theorem exclude362 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 362 + 1) (hqd : q ∣ 2 ^ 362 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 362 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors362 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors366 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨733, prime733⟩, ⟨1709, prime1709⟩, ⟨3456749, prime3456749⟩, ⟨5080081, prime5080081⟩, ⟨368140581013, prime368140581013⟩, ⟨667055378149, prime667055378149⟩, ⟨4209508589941, prime4209508589941⟩, ⟨12836737570021, prime12836737570021⟩, ⟨19125556519918081, prime19125556519918081⟩, ⟨414194958733796530899181, prime414194958733796530899181⟩]

theorem exclude366 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 366 + 1) (hqd : q ∣ 2 ^ 366 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 366 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors366 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors386 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨773, prime773⟩, ⟨3089, prime3089⟩, ⟨148997, prime148997⟩, ⟨14402030644704405877, prime14402030644704405877⟩, ⟨635283689603233836449, prime635283689603233836449⟩, ⟨378791300027089635677652285973, prime378791300027089635677652285973⟩, ⟨25564774360363212740382247547878573, prime25564774360363212740382247547878573⟩]

theorem exclude386 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 386 + 1) (hqd : q ∣ 2 ^ 386 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 386 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors386 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors398 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨797, prime797⟩, ⟨76554648784441, prime76554648784441⟩, ⟨2099073106303095025303885460879717918033130293, prime2099073106303095025303885460879717918033130293⟩, ⟨1008116715344410461444141839610180239223178503751442552629, prime1008116715344410461444141839610180239223178503751442552629⟩]

theorem exclude398 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 398 + 1) (hqd : q ∣ 2 ^ 398 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 398 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors398 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors402 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨269, prime269⟩, ⟨3217, prime3217⟩, ⟨10453, prime10453⟩, ⟨132661, prime132661⟩, ⟨192961, prime192961⟩, ⟨15152453, prime15152453⟩, ⟨42875177, prime42875177⟩, ⟨214473433, prime214473433⟩, ⟨2559066073, prime2559066073⟩, ⟨71848008781, prime71848008781⟩, ⟨175132692529, prime175132692529⟩, ⟨9739278030221, prime9739278030221⟩, ⟨15704900959651293774270521395753, prime15704900959651293774270521395753⟩]

theorem exclude402 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 402 + 1) (hqd : q ∣ 2 ^ 402 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 402 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors402 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors422 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨95110361, prime95110361⟩, ⟨18455044087121, prime18455044087121⟩, ⟨178325724886188112393573476458482965256782477560753, prime178325724886188112393573476458482965256782477560753⟩, ⟨6920400848110359047653995057624941367485834954585997077, prime6920400848110359047653995057624941367485834954585997077⟩]

theorem exclude422 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 422 + 1) (hqd : q ∣ 2 ^ 422 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 422 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors422 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors434 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨5581, prime5581⟩, ⟨8681, prime8681⟩, ⟨31249, prime31249⟩, ⟨49477, prime49477⟩, ⟨384773, prime384773⟩, ⟨776729668507005203702993, prime776729668507005203702993⟩, ⟨139335546032913681584758997, prime139335546032913681584758997⟩, ⟨867988564747274927163124868127898657976489313137639569, prime867988564747274927163124868127898657976489313137639569⟩]

theorem exclude434 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 434 + 1) (hqd : q ∣ 2 ^ 434 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 434 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors434 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors438 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨293, prime293⟩, ⟨877, prime877⟩, ⟨9929, prime9929⟩, ⟨1013533, prime1013533⟩, ⟨371335727233, prime371335727233⟩, ⟨704710824913, prime704710824913⟩, ⟨649301712182209, prime649301712182209⟩, ⟨9444732965601851473921, prime9444732965601851473921⟩, ⟨142406868765525436670617, prime142406868765525436670617⟩, ⟨18478609113710122023550126425157, prime18478609113710122023550126425157⟩]

theorem exclude438 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 438 + 1) (hqd : q ∣ 2 ^ 438 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 438 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors438 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors446 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨11597, prime11597⟩, ⟨6530333, prime6530333⟩, ⟨95768689, prime95768689⟩, ⟨52016435676012089, prime52016435676012089⟩, ⟨6912010464887165201, prime6912010464887165201⟩, ⟨5150313398606574060240971858429891941, prime5150313398606574060240971858429891941⟩, ⟨2705981985587527191852752325795076108854553, prime2705981985587527191852752325795076108854553⟩]

theorem exclude446 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 446 + 1) (hqd : q ∣ 2 ^ 446 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 446 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors446 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors458 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨2749, prime2749⟩, ⟨5523481, prime5523481⟩, ⟨602633653, prime602633653⟩, ⟨33074236421, prime33074236421⟩, ⟨84948746297, prime84948746297⟩, ⟨6211454306149, prime6211454306149⟩, ⟨44185520789894155033573, prime44185520789894155033573⟩, ⟨979593335915791354913977669, prime979593335915791354913977669⟩, ⟨21535805979875847804128272826013997, prime21535805979875847804128272826013997⟩]

theorem exclude458 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 458 + 1) (hqd : q ∣ 2 ^ 458 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 458 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors458 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors474 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨317, prime317⟩, ⟨151681, prime151681⟩, ⟨18890331057055511701, prime18890331057055511701⟩, ⟨381364611866507317969, prime381364611866507317969⟩, ⟨604462909806215075725313, prime604462909806215075725313⟩, ⟨1487840558911519281039078769, prime1487840558911519281039078769⟩, ⟨2408840984250243046611173150925486103064449, prime2408840984250243046611173150925486103064449⟩]

theorem exclude474 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 474 + 1) (hqd : q ∣ 2 ^ 474 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 474 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors474 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors482 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨2640397, prime2640397⟩, ⟨15594629, prime15594629⟩, ⟨76119208744309, prime76119208744309⟩, ⟨225486428396474227112409054380791819318562873, prime225486428396474227112409054380791819318562873⟩, ⟨3533694129556768659166595001485837028996511802181406170435598282024550401, prime3533694129556768659166595001485837028996511802181406170435598282024550401⟩]

theorem exclude482 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 482 + 1) (hqd : q ∣ 2 ^ 482 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 482 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors482 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors494 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨229, prime229⟩, ⟨457, prime457⟩, ⟨1613, prime1613⟩, ⟨104729, prime104729⟩, ⟨515737, prime515737⟩, ⟨525313, prime525313⟩, ⟨2638949, prime2638949⟩, ⟨531455155350809, prime531455155350809⟩, ⟨1824266557538578174916103390028454586929, prime1824266557538578174916103390028454586929⟩, ⟨100319871877063413185018007465640733935158188658416446422313, prime100319871877063413185018007465640733935158188658416446422313⟩]

theorem exclude494 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 494 + 1) (hqd : q ∣ 2 ^ 494 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 494 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors494 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors518 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨149, prime149⟩, ⟨593, prime593⟩, ⟨6217, prime6217⟩, ⟨184481113, prime184481113⟩, ⟨231769777, prime231769777⟩, ⟨2035259884744589189, prime2035259884744589189⟩, ⟨114193878466223527772144221955949216864968539889, prime114193878466223527772144221955949216864968539889⟩, ⟨9593963676285821579895400611891812054374771943664575363659273, prime9593963676285821579895400611891812054374771943664575363659273⟩]

theorem exclude518 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 518 + 1) (hqd : q ∣ 2 ^ 518 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 518 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors518 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors542 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨97561, prime97561⟩, ⟨10474693, prime10474693⟩, ⟨104167755499168696693743867494211841, prime104167755499168696693743867494211841⟩, ⟨3477396520339709531699943780276325113101, prime3477396520339709531699943780276325113101⟩, ⟨7778262174697629363453785911921127017017123583828869656300351035087381155797, prime7778262174697629363453785911921127017017123583828869656300351035087381155797⟩]

theorem exclude542 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 542 + 1) (hqd : q ∣ 2 ^ 542 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 542 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors542 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors546 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨53, prime53⟩, ⟨113, prime113⟩, ⟨157, prime157⟩, ⟨313, prime313⟩, ⟨1093, prime1093⟩, ⟨1093, prime1093⟩, ⟨1249, prime1249⟩, ⟨1429, prime1429⟩, ⟨1613, prime1613⟩, ⟨3121, prime3121⟩, ⟨4733, prime4733⟩, ⟨14449, prime14449⟩, ⟨21841, prime21841⟩, ⟨503413, prime503413⟩, ⟨1948129, prime1948129⟩, ⟨467811806281, prime467811806281⟩, ⟨8861085190774909, prime8861085190774909⟩, ⟨556338525912325157, prime556338525912325157⟩, ⟨275700717951546566946854497, prime275700717951546566946854497⟩, ⟨3194753987813988499397428643895659569, prime3194753987813988499397428643895659569⟩]

theorem exclude546 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 546 + 1) (hqd : q ∣ 2 ^ 546 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 546 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors546 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors554 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨1109, prime1109⟩, ⟨232681, prime232681⟩, ⟨98002601, prime98002601⟩, ⟨1093620377, prime1093620377⟩, ⟨4343215646437, prime4343215646437⟩, ⟨365883785511434081, prime365883785511434081⟩, ⟨987879984327104437, prime987879984327104437⟩, ⟨6127581899703807800001946665349, prime6127581899703807800001946665349⟩, ⟨44330544153812472562387530302993597418712010163095512613990869, prime44330544153812472562387530302993597418712010163095512613990869⟩]

theorem exclude554 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 554 + 1) (hqd : q ∣ 2 ^ 554 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 554 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors554 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

end Range1.Ordinary

namespace Range1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eligibleValues : List ℕ := [2, 6, 14, 26, 38, 42, 62, 74, 78, 86, 98, 114, 122, 134, 146, 158, 182, 186, 194, 206, 218, 222, 254, 258, 266, 278, 294, 302, 314, 326, 338, 362, 366, 386, 398, 402, 422, 434, 438, 446, 458, 474, 482, 494, 518, 542, 546, 554]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def obstructionModulus : ℕ → ℕ
  | 10 => 5
  | 18 => 9
  | 22 => 11
  | 30 => 5
  | 34 => 17
  | 46 => 23
  | 50 => 5
  | 54 => 9
  | 58 => 29
  | 66 => 11
  | 70 => 5
  | 82 => 41
  | 90 => 5
  | 94 => 47
  | 102 => 17
  | 106 => 53
  | 110 => 5
  | 118 => 59
  | 126 => 9
  | 130 => 5
  | 138 => 23
  | 142 => 71
  | 150 => 5
  | 154 => 11
  | 162 => 9
  | 166 => 83
  | 170 => 5
  | 174 => 29
  | 178 => 89
  | 190 => 5
  | 198 => 9
  | 202 => 101
  | 210 => 5
  | 214 => 107
  | 226 => 113
  | 230 => 5
  | 234 => 9
  | 238 => 17
  | 242 => 11
  | 246 => 41
  | 250 => 5
  | 262 => 131
  | 270 => 5
  | 274 => 137
  | 282 => 47
  | 286 => 11
  | 290 => 5
  | 298 => 149
  | 306 => 9
  | 310 => 5
  | 318 => 53
  | 322 => 23
  | 330 => 5
  | 334 => 167
  | 342 => 9
  | 346 => 173
  | 350 => 5
  | 354 => 59
  | 358 => 179
  | 370 => 5
  | 374 => 11
  | 378 => 9
  | 382 => 191
  | 390 => 5
  | 394 => 197
  | 406 => 29
  | 410 => 5
  | 414 => 9
  | 418 => 11
  | 426 => 71
  | 430 => 5
  | 442 => 17
  | 450 => 5
  | 454 => 227
  | 462 => 11
  | 466 => 233
  | 470 => 5
  | 478 => 239
  | 486 => 9
  | 490 => 5
  | 498 => 83
  | 502 => 251
  | 506 => 11
  | 510 => 5
  | 514 => 257
  | 522 => 9
  | 526 => 263
  | 530 => 5
  | 534 => 89
  | 538 => 269
  | 550 => 5
  | _ => 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem residueSieve :
    ∀ d : Fin 555, d.val % 4 = 2 → d.val ∉ eligibleValues →
      0 < obstructionModulus d.val ∧
      (2 * d.val) % obstructionModulus d.val = 0 ∧
      ∀ b : Fin (obstructionModulus d.val),
        (b.val ^ 2 + 3) % obstructionModulus d.val ≠ 0 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The finite divisor search for the interval ending at 554. -/
theorem excludeRange1 {d p q n : ℕ}
    (hi : d ≤ 554) (h4 : d % 4 = 2)
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ d + 1) (hqd : q ∣ 2 ^ d + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : d ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2))
    (hn : n % 2 = 1) (hdn : 2 * d ∣ n ^ 2 + 3) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have possible : d ∈ eligibleValues := by
    by_contra missing
    obtain ⟨positive, divides, noRoot⟩ := residueSieve ⟨d, by omega⟩ h4 missing
    let m := obstructionModulus d
    let residue : Fin m := ⟨n % m, Nat.mod_lt _ positive⟩
    have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero divides).trans hdn)
    have eq : ((n % m) ^ 2 + 3) % m = (n ^ 2 + 3) % m :=
      ((Nat.mod_modEq n m).pow 2).add_right 3
    exact noRoot residue (eq.trans hz)
  simp only [eligibleValues, List.mem_cons, List.not_mem_nil, or_false] at possible
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Range1.Ordinary.exclude2 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude6 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude14 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude26 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude38 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude42 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude62 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude74 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude78 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude86 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude98 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude114 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude122 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude134 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude146 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude158 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude182 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude186 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude194 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude206 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude218 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude222 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude254 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude258 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude266 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude278 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude294 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude302 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude314 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude326 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude338 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude362 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude366 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude386 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude398 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude402 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude422 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude434 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude438 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude446 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude458 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude474 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude482 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude494 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude518 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude542 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude546 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range1.Ordinary.exclude554 hp hq hpd hqd hpbig hpq hg h8 he

end Range1

-- Step mo-239499.R2.H1.R1.H2.R2.H1
-- Credit: @Alienchisel

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2.H1 := by
  intro d hi h4 p q hp hq hpd hqd hpbig hpq hg n hn hdn
  exact Range1.excludeRange1 hi h4 hp hq hpd hqd hpbig hpq hg hn hdn
