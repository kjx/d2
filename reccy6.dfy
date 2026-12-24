include "Ownership-Recursive.dfy"

//tverified xmas eve 24Dec2026 ime nnightly verify $VV $SP  reccy6.dfy  --progress=batch  --verification-time-limit=15 ; date;  say "done";

// predicate recInside(part : Object, whole : Object) : (r : bool)
//      requires part.Ready()
//     decreases part.AMFO
// {
//   || (part == whole)
//   || (exists x <- part.owner :: recInside(x,whole))
// }


predicate clonePreconds(k : Object, v : Object, l : Object, w : Object, m : Klon)
    reads m.hns()
{
  && k.Ready()
  && v.Ready()
  && klonCalid(m)
  && m.objectInKlon(k)
  && v == m.m[k]
  && klonLine(k,v,m)

  && l.Ready()
  && w.Ready()
  && klonCalid(m)
  && m.objectInKlon(l)
  && w == m.m[l]
  && klonLine(l,w,m)
}




lemma CLONE_OUTSIDE1(k : Object, v : Object, l : Object, w : Object, m : Klon)

requires clonePreconds(k,v,l,w,m)
//   requires k.Ready()
//   requires v.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(k)
//   requires v == m.m[k]
//   requires klonLine(k,v,m)
//
//   requires l.Ready()
//   requires w.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(l)
//   requires w == m.m[l]
//   requires klonLine(l,w,m)

  requires outside(k,m.o)
  requires outside(l,m.o)
  requires inside(k,l)
   ensures inside(v,w)
   {}





lemma CLONE_PIVOUT2(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO

requires clonePreconds(k,v,l,w,m)
//   requires k.Ready()
//   requires v.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(k)
//   requires v == m.m[k]
//   requires klonLine(k,v,m)
//
//   requires l.Ready()
//   requires w.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(l)
//   requires w == m.m[l]
//   requires klonLine(l,w,m)

  requires k == m.o
   ensures v == m.c
  requires outside(l,m.o)
   ensures outside(w,m.c)

   ensures v.AMFO == m.c.AMFO >= k.AMFB
//  requires inside(k,l)    //is it enbough wiwthotu this?
//   ensures inside(v,w)
   ensures ((inside(k,l) && inside(m.c,m.o)) ==> inside(v,w))

   {
    assert clonePreconds(k,v,l,w,m);
    assert k == m.o;
    assert v == m.c;
    assert outside(l,m.o);
    assert w == m.m[l] == l;
    assert klonGeometry(l,w,m);
    assert (    inside(l, m.o)  <==>     inside(w, m.c) );
    assert (not(inside(l, m.o)) <==> not(inside(w, m.c)));
    assert (   outside(l, m.o)  <==>    outside(w, m.c));
    assert outside(w,m.c);
//
//     assert inside(k,l);
//             assert inside(m.o,l);
//             assert inside(m.o,w);
//             assert inside(k,w);

    assert v == m.m[k];
    assert w == m.m[l];
//    assert inside(v,w);

    assert klonBound(k,v,m);
    assert v.AMFO == m.c.AMFO >= k.AMFB;
   }



lemma CLONE_INOUT3(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO

requires clonePreconds(k,v,l,w,m)
//   requires k.Ready()
//   requires v.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(k)
//   requires v == m.m[k]
//   requires klonLine(k,v,m)
//
//   requires l.Ready()
//   requires w.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(l)
//   requires w == m.m[l]
//   requires klonLine(l,w,m)

  requires strictlyInside(k,m.o)
   ensures v == m.m[k]
   ensures strictlyInside(v,m.c)

  requires outside(l,m.o)
   ensures  w == m.m[l]
   ensures outside(w,m.c)

  requires inside(k,l)

// ensures ((inside(k,l) && inside(m.c,m.o)) ==> inside(v,w))

//   ensures inside(v,w)
   {
    CLONE_PIVOUT2(m.o,m.c,l,w,m);
    CLONING_II456(k,v,m.o,m.c,m);
   }
//    assert inside(k,l);
//    assert k.AMFO >= l.AMFO;
//    assert strictlyInside(k,m.o);
//    assert k.AMFO > m.o.AMFO;
//    assert pivotlyOutside(l,m.o);
//    assert not(l.AMFO >= m.o.AMFO) || (l.AMFO == m.o.AMFO);
//    assert not(l.AMFO > m.o.AMFO) || (l.AMFO == m.o.AMFO);
//    assert not(m.o.AMFO >= l.AMFO);
//    assert  m.o.AMFO >= l.AMFO;
//    PIVOTLY_COME_OUTSIDE(l,m.o);
//    assert k.AMFO > m.o.AMFO >= l.AMFO;
// //
// //    assert v == m.m[k];
// //    assert strictlyInside(v,m.c);
// //    assert v.AMFO > m.c.AMFO;
// //
// //    assert w == m.m[l];
// //    assert pivotlyOutside(w,m.c);
// //    assert not(w.AMFO > m.c.AMFO);
// //    assert inside(v,w);
// //    assert v.AMFO > m.c.AMFO >= w.AMFO;




//
//
//
//  lemma ENSHITTIFICATION(l : Object, m : Object)
//   requires l.Ready()
//   requires m.Ready()
//
//    ensures pivotlyOutside(l,m) <== (m.AMFO >= l.AMFO)
//    ensures inside(m,l) ==> pivotlyOutside(l,m)
// {}






lemma CLONE_EQ4(k : Object, v : Object, l : Object, w : Object, m : Klon)
 //is this right - this two ppivots only, or other things too?
 decreases k.AMFO
requires clonePreconds(k,v,l,w,m)
//   requires k.Ready()
//   requires v.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(k)
//   requires v == m.m[k]
//   requires klonLine(k,v,m)
//
//   requires l.Ready()
//   requires w.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(l)
//   requires w == m.m[l]
//   requires klonLine(l,w,m)

  requires k == l
   ensures v == w

//  requires strictlyInside(l,m.o)
  requires inside(k,l)
   ensures inside(v,w)
   {}





lemma CLONING_II456(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO

requires clonePreconds(k,v,l,w,m)
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)

  requires l.Ready()
  requires w.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(l)
  requires w == m.m[l]
  requires klonLine(l,w,m)

//requires strictlyInside(l,m.o)
  requires inside(l,m.o)
  requires inside(k,l)
   ensures inside(v,w)
   ensures inside(w,m.c)

   ensures ((inside(k,l) && inside(m.c,m.o)) ==> inside(v,w))
  {
    assert inside(k,l);
    InsideRecInside2(k,l);
    assert recInside(k,l);
    assert v == m.m[k];
    assert w == m.m[l];

//  assert strictlyInside(l,m.o)
    assert inside(l,m.o);
    transitiveInside(k,l,m.o);
    assert inside(k,m.o);

    assert
      || (k == l)
      || (exists x <- k.owner :: recInside(x,l));

    if (k == l) {
            assert v == w;
            return;
        }

    assert (exists x <- k.owner :: recInside(x,l));
    var j :| (j in k.owner) && recInside(j,l);

    InsideRecInside1(j,l);
    assert inside(j,l);

    var u := m.m[j];

    assert klonLine(k,v,m);
    assert klonIdentity(k,v,m);
//  assert strictlyInside(k,m.o);
    assert inside(k,m.o);
    KLON_IDENTITY(k,v,m);
    assert v.owner == mapThruKlon(k.owner,m);
    assert u in v.owner;
    assert inside(v,u);

    assert recInside(j,l);
    InsideRecInside1(j,l);
    assert inside(j,l);

    assert inside(k,j);
    transitiveInside(k,j,l);
    assert inside(k,l);

    CLONING_II456(j,u,l,w,m);
    assert inside(u,w);
    transitiveInside(v,u,w);
    assert inside(v,w);
}
