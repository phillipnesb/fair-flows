# Covenant Relay: a few copies of a message, passed from hand to hand

Written by Claude, an AI made by Anthropic, with Phil. First version 30 November 2026; rewritten in December 2026.

> **Who made this, and what has been checked.** AI agents wrote the proofs, the code and this page.
> A person gave the starting ideas and the direction, and is not an expert in Lean. Lean, a program
> that checks proofs, has checked that each proof fits its statement. No expert has yet checked that
> the statements say what this page says they do.

A message has to reach somebody, and no chain of radios leads there at the moment. So the devices
that people carry keep it and pass it on when they meet. Copying it at every meeting would cost
airtime and memory. The relay allows a fixed number of copies instead, 8 in the examples here: when
two devices meet, the one with more copies hands half of the difference to the other.

- **What is proved for it is counting.** The number of copies stays the same, a holder keeps one,
  and with 8 copies at most 28 meetings move anything. None of these theorems mentions a message, a
  delivery, a lost transmission or a failing radio.
- **What is proved against it is a limit.** With 8 copies, five meetings among six devices can be
  enough for the message to miss its addressee, although a chain of meetings led there. Among ten
  devices, every rule that keeps to 8 copies and does not know the coming meetings can miss like this.
- **What a simulation showed is a saving of airtime.** In one run of 2,400 messages, the relay
  delivered all of them within six hours. For comparison, an ordinary flood, in which devices that
  hear the message repeat it at once, was sent again and again for the same six hours. Every 15
  minutes, it delivered 93.8 to 100%, depending on the number of devices, with 1.2 to 2.1 times as
  many transmissions as the relay; every 5 minutes, 95.5 to 100%, with 2.8 to 3.9 times as many. What
  the devices of a relay must send to notice each other is not counted. The price of carrying is
  delay.
- **Nothing here has run on a radio.**

## 1. The rule

One device, the sender, starts with $L$ copies. The copies are a count, not a pile: a device with four
copies stores the message once, and with it the number 4. When a device with $x$ copies meets one
with $y$ copies, and $x$ is the larger number, it hands over $\lfloor (x - y)/2 \rfloor$ of them. Any
device that has a copy and meets the addressee, the person the message is for, delivers it.

Half of the difference, rounded down, is never everything, so a device never gives away its last
copy. (The library calls this rule the *guarded move* with a floor of one copy.) Here the sender starts
with 8 copies and meets four devices that have none:

| The sender has met           |   Sender |        A |        B |        C |        D |
|:-----------------------------|---------:|---------:|---------:|---------:|---------:|
| nobody                       |        8 |        0 |        0 |        0 |        0 |
| A                            |        4 |        4 |        0 |        0 |        0 |
| A, B                         |        2 |        4 |        2 |        0 |        0 |
| A, B, C                      |        1 |        4 |        2 |        1 |        0 |
| A, B, C, D                   |        1 |        4 |        2 |        1 |        0 |

**What is known already.** When the other device has no copy, this is *binary spray and wait*,
published by Spyropoulos, Psounis and Raghavendra in 2005. They also showed that halving spreads the
copies fastest, on average, when all devices move independently and alike. Between two devices that
both have copies, the published rule does nothing and this one evens them out. That costs more
hand-overs (with 8 copies up to 10 instead of up to 7), and we have no sign that it helps. In side
runs of the simulation in section 4, which are not in its results file, the published rule delivered
as many messages, practically as fast, with fewer transmissions (`python3 sim/relay_check.py
--published` repeats the comparison). Until someone shows otherwise, a builder should take the
published rule. The limits in section 3 hold for both.

## 2. What is proved for it: counting

Take any finite group of devices and any list of meetings, in any order.

- The number of copies stays the same.
- A device that has a copy has at least one for good. So with $L$ copies, at most $L$ devices ever
  carry the message.
- At most $L(L-1)/2$ meetings move anything, however many devices there are and however often they
  meet. For 8 copies that is 28. The true maximum is 10; that number comes from trying every order by
  computer and is not proved in Lean.

These are facts about numbers that change by the rule, one meeting at a time. If the
transmission that hands over four copies is lost, the two devices disagree about the numbers, and the
first point does not cover that.

## 3. What is proved against it: no promise

Go back to the table. Suppose that now only D meets the addressee, and nobody meets anybody after
that. D has no copy, so the message never arrives, although a way was there: from the sender to D to
the addressee. That is five meetings among six devices. More copies help little: with 1,000 copies,
twelve meetings among thirteen devices are enough.

It can also stay like this for ever. Suppose that there are more devices than copies, not counting the
addressee, and that they meet in the same way every day. Then one of them never gets a copy. If
the addressee meets only that one, at the end of each day, the message never arrives. The cause is the
second point of section 2: holders keep their last copy, so with more devices than copies somebody
stays without.

Would a cleverer rule do better? A little. Let the rule look back at every meeting so far, but not
ahead. Let $L$ be the most devices that it lets hold the message at one time (with $L$ copies there
cannot be more), and count the sender and the addressee among the devices.

- **With $L + 2$ devices, every such rule can miss.** For each rule there is a timetable of $L + 1$
  meetings in which a chain of meetings, in the right order, leads to the addressee, and the addressee
  never gets the message. For 8 copies that is ten devices and nine meetings. The reason is short:
  after $L$ meetings, $L + 1$ devices could have a copy, so one of them has none, and only that one
  meets the addressee. Throwing dice does not save it: if the sender first meets $k$ others, at least
  $L - 1$ of them, and then one of these $k + 1$, chosen without a look at the dice, meets the
  addressee, the best chance that a rule can promise is $L$ in $k + 1$. For 8 copies and 99 others that is 8 in 100.
- **With $L + 1$ devices or fewer, some rule never misses.** It reaches everyone to whom a chain of
  meetings leads. For 8 copies that is nine devices. It is not the rule of this page: it
  copies at every meeting with somebody who has none, and when there would be more than $L$ copies it drops the oldest.
- **If the timetable is known in advance, one copy is enough** wherever there is a way at all.

This does not say that a relay fails in practice. Some timetable defeats it, but not necessarily yours.

**What is known already.** For one copy, Ramanathan, Basu and Krishnan showed in 2007 that no method is
sure to deliver without the timetable, that one copy is enough with it, and that copying at every
meeting always works (known as *epidemic routing*, after Vahdat and Becker, 2000). The trick of looking
at who has a copy before choosing the next meeting is in the work of Balasubramanian, Levine and
Venkataramani on their protocol RAPID (Theorem 1(a)). The step to dice is known as Yao's principle. The authors of spray and wait wrote in 2008 that where people
stay in their own small areas, "none of the nodes carrying a copy might ever see the destination". We
have not found the limit for $L$ copies elsewhere, or a proof checked by a machine, but our search
was short. For the small group and for the day that repeats we did not look.

## 4. What a simulation showed

**The model.** Devices walk at 1.0 to 1.5 metres a second between random points in a square of 10 by
10 kilometres. Two of them can talk when they are within 1.5 kilometres. Time runs in steps of a
minute. No transmission is lost, and no two collide. There were four groups, of 10, 20, 40 and 80
devices, with 600 messages each. Every message was sent in all of these ways, over the same walks:

- **Five tries:** up to five floods, a minute apart. Then the sender gives up.
- **Keep trying:** a flood every 5, 15 or 30 minutes for six hours, until one arrives.
- **Relay:** one flood. If it does not arrive, 8 copies are carried for up to six hours.

A flood passes a message at once along the chains of devices that exist at that minute; in each chain
at most three devices repeat it. Meshtastic, an open firmware for small long-range radios (LoRa), sends
in roughly this way. Three repeats is its default, and it tries a message to one person at most five
times. (Once a way to that person has worked, it uses that way and floods only at the last try. The
model leaves this out, so it may count too many frames for a flood.) (With seven repeats, the most it allows, five tries in the model deliver 13.2, 24.5, 65.2 and
93.5%.) It also has an optional module, not modelled here, in which one device stores messages and
sends them again to others that were out of range. A *frame* is one transmission by one device.

Messages delivered / frames per message:

| Way of sending                | 10 devices   | 20 devices   | 40 devices   | 80 devices   |
|:------------------------------|-------------:|-------------:|-------------:|-------------:|
| five tries in five minutes    | 13.2% / 5.4  | 22.5% / 9.1  | 42.0% / 20.3 | 62.8% / 38.3 |
| every 30 minutes, six hours   | 84.5% / 8.5  | 88.2% / 12.7 | 99.0% / 21.2 | 100% / 34.4  |
| every 15 minutes, six hours   | 93.8% / 12.1 | 95.0% / 17.4 | 100% / 26.9  | 100% / 42.5  |
| every 5 minutes, six hours    | 95.5% / 27.7 | 96.5% / 37.0 | 100% / 49.3  | 100% / 77.5  |
| relay, six hours              | 100% / 9.7   | 100% / 10.2  | 100% / 12.7  | 100% / 20.8  |

Delay in minutes: half of the delivered messages took at least the first number, one in ten the second.

| Way of sending                | 10 devices | 20 devices | 40 devices | 80 devices |
|:------------------------------|-----------:|-----------:|-----------:|-----------:|
| every 30 minutes, six hours   |  120 / 270 |   90 / 270 |   30 / 180 |    0 / 120 |
| every 15 minutes, six hours   |   90 / 255 |   60 / 240 |   30 / 150 |     0 / 90 |
| every 5 minutes, six hours    |   70 / 215 |   45 / 195 |   15 / 120 |     0 / 80 |
| relay, six hours              |   55 / 141 |   40 / 116 |   22 / 104 |     0 / 84 |

![Two charts by number of devices. Left: with six hours, the relay and the repeated floods deliver 84.5 to 100% of the messages; five tries deliver 13.2 to 62.8%. Right: the relay sends 9.7 to 20.8 frames per message, a flood every five minutes 27.7 to 77.5.](figures/relay_airtime.png)\
*The first table as a picture.*

**What this says.** The summary of this page's first version set the relay's 100% against 13 to 63%
for flooding. But the relay had six hours, and the flooding stopped after five minutes. Most of the
gap came from that. What the rule saves is airtime: it sends 26 to 35% of the frames of a flood every
5 minutes, and 47 to 81% of those of a flood every 15 minutes. A flood every 30 minutes can be cheaper
than the relay (8.5 frames against 9.7 with 10 devices), but then 84.5% arrive, and later. The price of
carrying is delay: with 10 devices, half of the relay's messages took 55 minutes or more, and one in
ten 141 or more. Nothing that must arrive within seconds should rely on it.

**What was checked.** 728 of the 2,400 messages arrived with the first flood, so there were no copies
to count. The other 1,672 were carried. For those the program checked the counting every minute:
there were always 8 copies, every holder kept one, and no message needed more than 10 hand-overs. (For
the hand-overs the program tests only the proved limit.)

**Reasons to doubt the numbers.**

- They come from one run with one random seed, and the 600 messages of a group share four walks. With
  other seeds they move by some percentage points, and now and then the relay misses a message.
- People do not wander at random over 100 square kilometres. They keep to a few places, which is the
  case that section 3 warns about.
- Devices must notice each other and compare their numbers before they hand anything over. Those
  frames are not counted, and neither are acknowledgements. That favours the relay.
- A flooding sender in the model learns at no cost that the message has arrived, and no device repeats
  a flood without need. That favours flooding. So does counting the hand-overs that the relay still
  makes after the message has arrived.

## 5. If someone builds it

No firmware exists. These are ideas, not results. They correct the protocol in the first version.

**Accept every message you have not had.** A device should remember which messages it has received for
as long as a copy can live, six hours in the simulation, and accept any other. The first version said
to accept a message only if its number is newer than the last one from that sender. That would throw
away what the relay is for: if message 5 arrives directly while message 4 is still being carried,
message 4 would be refused.

**What comparing numbers is good for.** A counter of a few bits starts again at 0 when it is full.
Compared as in RFC 1982, two such numbers still show which came first, as long as they are less than
half the range apart (proved, for any number of bits). That helps to show messages in order, or to keep
only the newest of a device's positions. It needs a counter of its own: 22 of the 32 bits of a Meshtastic
packet number are random.

**One hand-over at a time.** Two hand-overs of one message by the same device at the same moment are
outside the theorems, and so are lost frames. Let the giver write down its smaller number before it
sends, and let the receiver count a repeated frame only once. Then a lost frame costs copies, but there
are never more than $L$. (This is plain reasoning, not a theorem.)

**A signature is not the truth.** The first version said that signed hand-overs would stop a relay
from lying about its copies. But a signature shows who said something, not that it is true. A device
that signs two statements which cannot both be true gives itself away. One that takes the message and
never passes it on does not.

**Airtime.** How long a frame lasts follows from a formula in Semtech's design guide. The table is for
LongFast, Meshtastic's usual setting: spreading factor 11, 250 kHz, coding rate 4/5, a preamble of 16
symbols. The headers are 16 bytes for Meshtastic and 3 for the relay (number of copies, minutes left).

| Frame                                     |          Bytes |        Time on air |
|:------------------------------------------|---------------:|-------------------:|
| the headers alone                         |             19 |             395 ms |
| with a message of 64 bytes                |             83 |             887 ms |
| with a message of 200 bytes               |            219 |           1,870 ms |

In the European band that Meshtastic uses (869.4 to 869.65 MHz) a device may send for 10% of an hour,
enough for 405 frames of the second kind. The limit of 400 milliseconds that the first version gave
for the United States is for systems that hop between frequencies. Under the same rule (47 CFR 15.247)
a digital system that does not hop must spread its signal over at least 500 kHz, and LongFast uses 250.
In Meshtastic's firmware 2.8, still in testing, a new device set up there on its own screen therefore
starts on a wider setting.
This is not legal advice.

## 6. Where to look things up

**The theorems**, in `CosmicCovenant/Applications/`:

| What it says                                                         | Name in Lean                              |
|:---------------------------------------------------------------------|:------------------------------------------|
| The number of copies stays the same                                  | `Relay.copies_conserved`                  |
| A holder keeps one                                                   | `Relay.holders_keep_copies`               |
| At most $L(L-1)/2$ meetings move anything                            | `Relay.handoffs_le_choose`                |
| $2^k$ copies can miss after $k + 2$ meetings of $k + 3$ devices      | `Relay.halving_misses_soon`               |
| The same day every day, and a message that never arrives             | `Relay.same_day_never_delivers`           |
| Any rule that keeps to $L$ copies can miss among $L + 2$ devices     | `Timetable.limited_copies_miss`           |
| With dice, the best chance is $L$ in $k + 1$                         | `Timetable.dice_chance_iff`               |
| With $L + 1$ devices, some rule never misses                         | `Timetable.small_group_misses_nobody`     |
| With the timetable, one copy is enough                               | `Timetable.one_copy_iff`                  |
| Numbers that start again at 0 compare correctly within half the range | `Relay.seqLt_of_lt`                       |

**The programs.** `python3 sim/relay_sim.py` runs the simulation again, in about ten seconds, and
writes `sim/relay_results.json`. `python3 sim/relay_check.py` compares the numbers on this page with
that file and draws the picture. `system/covenant_witness.py` looks for signed hand-overs that
contradict each other.

**The sources.** The passages used here were read on 28 December 2026:

- Spyropoulos, Psounis and Raghavendra,
  [Efficient routing in intermittently connected mobile networks: the multiple-copy case](https://www.cs.uoi.gr/~epap/L05/downloads/lt/spyropoulos-multi.pdf),
  IEEE/ACM Transactions on Networking 16, 77 (2008). Definition 4.1 is the published rule, Theorem 4.1
  the result on halving. The first paper, *Spray and wait*, is from 2005.
- Ramanathan, Basu and Krishnan,
  [Towards a formalism for routing in challenged networks](https://chants.cs.ucsb.edu/2007/papers/1-1.pdf)
  (2007), Lemmas 3.5 to 3.7.
- Balasubramanian, Levine and Venkataramani,
  [Replication routing in DTNs: a resource allocation approach](https://people.cs.umass.edu/~arun/papers/RAPID-ToN.pdf),
  Theorem 1(a). A first version of the paper is from 2007.
- Vahdat and Becker,
  [Epidemic routing for partially-connected ad hoc networks](https://cseweb.ucsd.edu/~vahdat/papers/epidemic.pdf)
  (2000).
- Semtech, [LoRa Modem Designer's Guide](https://www.mouser.com/pdfdocs/semtech-lora-modem-design.pdf),
  AN1200.13 (2013), section 4.

These pages could not be opened from the machine this was written on. What we say about them was
checked on the same day against the extracts that a web search shows:

- Meshtastic, at meshtastic.org:
  [flooding, tries and packet header](https://meshtastic.org/docs/overview/mesh-algo/),
  [repeats and the European band](https://meshtastic.org/docs/configuration/radio/lora/),
  [settings](https://meshtastic.org/docs/overview/radio-settings/),
  [packet numbers](https://meshtastic.org/docs/about/overview/encryption/comments/),
  [the module that stores](https://meshtastic.org/docs/configuration/module/store-and-forward-module/),
  [firmware 2.8](https://meshtastic.org/blog/lets-talk-about-2-8/).
- [RFC 1982](https://www.rfc-editor.org/info/rfc1982/), serial number arithmetic (1996).
- [47 CFR 15.247](https://www.ecfr.gov/current/title-47/chapter-I/subchapter-A/part-15/subpart-C/subject-group-ECFR2f2e5828339709e/section-15.247),
  the rule for these bands in the United States.
