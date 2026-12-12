include "Ownership.dfy"
include "Bound.dfy"
include "Ownership-Flatten.dfy"
include "Set-Lemmata.dfy"


// lemma MULDOON000(soup : Owner, m : Klon)
//  //recursive version of getting from forall o x(o) == x'(o)
//  //to set o x(o) == set o x'(o)
// //decreases soup  (betterx` for recursion)
//   decreases soup
//    requires forall o <- soup :: o.Ready()
//    requires m.Calid()
//    requires m.allInKlon(soup)
//    requires soup <= m.m.Keys
//
//    requires forall o <- soup ::
//         collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
//     ensures (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
//             ==
//             (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)
// {
//   if (soup == {}) {
//       assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
//             ==
//             (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//      return; }
//
//   assert soup > {};
//     //  var o :| (o in soup) && (allAMFOs(soup) decreases to allAMFOs((soup - {o})));
//      var o :| (o in soup);
//      assert collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);
//
//      var sone := soup - {o};
//     assert o  in soup;
//     assert o !in sone;
// assert forall s <- sone :: s in soup;
// assert forall s <- soup | s != o :: (s in sone);
//
//     assert soup == sone + {o};
//
//   assert (soup nonincreases to (soup - {o}));
//
// allAMFOsNonincreases(soup,sone);
// MULDOON000(sone, m);
//
//   assert  (set o <- sone, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
//             ==
//             (set o <- sone, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//
// assert   collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);
//
//   assert  (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
//             ==
//             (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
// }



  lemma allAMFOsNonincreases(s1 : Owner, s0 : Owner)
 // (s1) > (s0)  ==>   allAMFOs(s1) nonincreases to  allAMFOs(s0)
  requires s1 > s0
   ensures allAMFOs(s1) >= allAMFOs(s0)
   ensures allAMFOs(s1) nonincreases to allAMFOs(s0)
   {}

  lemma allAMFOsDecreases(s1 : Owner, s0 : Owner)
 // allAMFOs(s1) > allAMFOs(s0)  ==>   allAMFOs(s1) decreases to  allAMFOs(s0)
  requires allAMFOs(s1) > allAMFOs(s0)
   ensures allAMFOs(s1) decreases to allAMFOs(s0)
   {}

//
// lemma MULDOON000_OLD(soup : Owner, pivot : Object, m : Klon)
//  //recursive version of getting from forall o x(o) == x'(o)
//  //to set o x(o) == set o x'(o)
// //decreases soup  (better for recursion)
//   decreases allAMFOs(soup), 2, 10
//    requires forall o <- soup :: o.Ready()
//    requires m.Calid()
//    requires m.o == pivot
//    requires m.allInKlon(soup)
//    requires soup <= m.m.Keys
//
//    requires forall o <- soup ::
//         collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
//     ensures (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
//             ==
//             (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)
// {
//   if (soup == {}) {
//       assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
//             ==
//             (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//      return; }
//
//   assert soup > {};
//      var o :| (o in soup);
//      assert collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);
//
//   var sone := soup - {o};
//
// MULDOON000_OLD(sone, pivot, m);
//
//   assert  (set o <- sone, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
//             ==
//             (set o <- sone, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//
//   assert soup == sone + {o};
//
//   assert  (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
//             ==
//             (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
// }


















lemma SetPlusMinus1<T>(whole : set<T>, most : set<T>, extra : T)
// whole == most + exxtra
 requires extra in whole
 requires whole - {extra} == most
  ensures most + {extra} == whole
  ensures forall x :: ((x in whole) && (x !in most)) ==> (x == extra)
{}





lemma MULDOON999(soup : Owner, m : Klon, closure : (Object,Object) -> Owner)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (betterx` for recursion)
  decreases soup
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        closure(o,m.o) == closure(m.m[o],m.c)
    ensures (set o <- soup, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo)
{
  if (soup == {}) {
      assert (set o <- soup, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo);
     return; }

  assert soup > {};
    //  var o :| (o in soup) && (allAMFOs(soup) decreases to allAMFOs((soup - {o})));
     var o :| (o in soup);
     assert closure(o,m.o) == closure(m.m[o],m.c);

     var sone := soup - {o};

    SetPlusMinus1(soup,sone,o);
    assert forall x :: ((x in soup) && (x !in sone)) ==> (x == o);

     assert o in soup;
     assert o !in sone;

     assert (soup decreases to (soup - {o}));

     MULDOON999(sone, m, closure);


  assert  (set x <- sone, ooo <- closure(x,m.o) :: ooo)
            ==
            (set x <- sone, ooo <- closure(m.m[x],m.c) :: ooo);
//
//   assert  (set x <- sone + {o}, ooo <- closure(x,m.o) :: ooo)
//             ==
//             (set x <- sone + {o}, ooo <- closure(m.m[x],m.c) :: ooo);

  assert soup == sone + {o};


forall x <- soup ensures ((set x <- soup, ooo <- closure(x,m.o) :: ooo)
                        ==
                          (set x <- soup, ooo <- closure(m.m[x],m.c) :: ooo))
    {
      if (x in sone)
        {
          assert closure(x,m.o) == closure(m.m[x],m.c);
        } else {
          assert (x !in sone) && (x in soup);
          assert x == o;
          assert closure(o,m.o) == closure(m.m[o],m.c);
          assert forall x :: ((x in soup) && (x !in sone)) ==> (x == o);
        }
    }


  assert  (set x <- soup, ooo <- closure(x,m.o) :: ooo)
            ==
            (set x <- soup, ooo <- closure(m.m[x],m.c) :: ooo);
}



lemma MULDOON888(soup : Owner, m : Klon)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (betterx` for recursion)
  decreases soup
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
    ensures (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)
{

     assert forall o <- soup :: collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);
     var xfun : (Object,Object) -> Owner := collectObjectOutsideAvoiding;
     assert forall o <- soup :: xfun(o,m.o) == xfun(m.m[o],m.c);


    MULDOON999(soup,m,collectObjectOutsideAvoiding)  by
    {
           assert forall o <- soup :: collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);

    }
}
