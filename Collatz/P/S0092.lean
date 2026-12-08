import Collatz.S.S0092
import Collatz.P.S0025
import Collatz.P.S0046
import Collatz.P.S0041
import Collatz.P.S0008

theorem Collatz.P.S0092 : Collatz.S.S0092 :=
  fun hd h23 => Collatz.P.S0025 (Collatz.P.S0046 Collatz.P.S0041 hd) Collatz.P.S0008 h23
