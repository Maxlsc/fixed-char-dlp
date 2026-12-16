/- MIT License. Ported from kzoacn/binary-logarithms. -/
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.TapeRelabel
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.PublicArithmetic
set_option autoImplicit true

/-!
# Polynomial-time discrete logarithms in binary fields

The proposition is defined in PublicStatement.lean using only Mathlib.
The machine, the number of symbols, the number of states, and the
polynomial time bound are fixed before the input word is quantified.
-/

namespace BinaryDLP

theorem polynomial_time : PolynomialTime := transport arithmetic_correct

end BinaryDLP

